//! Alternative structural ways of supplying every role of one observation.
use super::*;
use plumb_evaluate::roles::MAX_REDUCTION_HOPS;

const MAX_ROUTES: usize = 64;
const MAX_STEPS: usize = 16_384;

#[derive(Clone, Default, Eq, PartialEq, Ord, PartialOrd, Serialize)]
pub struct Route {
    pub uses_seeds: Names,
    pub add_predictions: Names,
    pub define_responses: BTreeMap<String, String>,
    pub via_rules: BTreeMap<String, String>,
    pub review_premises: Names,
}

#[derive(Clone, Copy)]
enum Edge<'a> {
    Rule(&'a Rule),
    Question(&'a Response),
}

impl<'a> Edge<'a> {
    fn apply(self, route: &mut Route) -> Option<&'a Names> {
        let (output, id, inputs, requires, selected, other) = match self {
            Self::Rule(r) => (
                &r.output,
                r.id.clone(),
                &r.inputs,
                &r.requires,
                &mut route.via_rules,
                &route.define_responses,
            ),
            Self::Question(q) => (
                &q.output,
                q.id(),
                &q.inputs,
                &q.requires,
                &mut route.define_responses,
                &route.via_rules,
            ),
        };
        // Two branches of one test must agree on how to supply a shared input.
        if other.contains_key(output) || selected.get(output).is_some_and(|prev| *prev != id) {
            return None;
        }
        selected.insert(output.clone(), id);
        route.review_premises.extend(requires.iter().cloned());
        Some(inputs)
    }
}

struct Walk<'a> {
    seeds: &'a Names,
    predictions: &'a Names,
    choices: BTreeMap<&'a str, Vec<Edge<'a>>>,
    limits: Names,
    steps: usize,
}

impl Walk<'_> {
    fn supply(&mut self, inputs: &Names, stack: &mut Names, mut routes: Vec<Route>) -> Vec<Route> {
        for role in inputs {
            if routes.is_empty() {
                break;
            }
            if !stack.insert(role.clone()) {
                self.limits.insert(format!("cycle through {role}"));
                return vec![];
            }
            if self.seeds.contains(role) {
                for r in &mut routes {
                    r.uses_seeds.insert(role.clone());
                }
            }
            if !self.predictions.contains(role) {
                if let Some(edges) = self.choices.get(role.as_str()).cloned() {
                    if stack.len() > MAX_REDUCTION_HOPS {
                        self.limits
                            .insert(format!("path exceeds {MAX_REDUCTION_HOPS} links at {role}"));
                        return vec![];
                    }
                    let mut next = Vec::new();
                    'choices: for edge in edges {
                        for r in &routes {
                            if self.steps == MAX_STEPS {
                                self.limits
                                    .insert(format!("stopped at {MAX_STEPS} route steps"));
                                break 'choices;
                            }
                            self.steps += 1;
                            let mut route = r.clone();
                            if let Some(needs) = edge.apply(&mut route) {
                                for result in self.supply(needs, &mut stack.clone(), vec![route]) {
                                    if next.len() == MAX_ROUTES {
                                        self.limits
                                            .insert(format!("kept at most {MAX_ROUTES} routes"));
                                        break 'choices;
                                    }
                                    next.push(result);
                                }
                            }
                        }
                    }
                    routes = next;
                } else {
                    for r in &mut routes {
                        r.add_predictions.insert(role.clone());
                    }
                }
            }
            stack.remove(role);
        }
        routes
    }
}

pub(super) fn alternatives<'a>(
    row: &Observation,
    seeds: &Names,
    predictions: &Names,
    rules: &'a [Rule],
    responses: impl Iterator<Item = &'a Response>,
) -> (Vec<Route>, Names) {
    let mut choices = BTreeMap::<&str, Vec<Edge<'_>>>::new();
    for rule in rules {
        choices
            .entry(&rule.output)
            .or_default()
            .push(Edge::Rule(rule));
    }
    for q in responses {
        choices
            .entry(&q.output)
            .or_default()
            .push(Edge::Question(q));
    }
    if row.roles.is_empty() {
        return (
            vec![],
            Names::from(["no declared observation roles".into()]),
        );
    }
    let mut walk = Walk {
        seeds,
        predictions,
        choices,
        limits: Names::new(),
        steps: 0,
    };
    let start = Route {
        review_premises: row.requires.union(&row.assumes).cloned().collect(),
        ..Default::default()
    };
    let mut routes = walk.supply(&row.roles, &mut Names::new(), vec![start]);
    routes.sort_by_key(|r| {
        (
            r.uses_seeds.is_empty(),
            r.add_predictions.len() + r.define_responses.len(),
            r.via_rules.len(),
        )
    });
    (routes, walk.limits)
}
