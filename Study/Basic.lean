/-!
# Example claim

Replace this file with the study's definitions and theorems. Every theorem that the README claims
is listed in `axioms.lean`.
-/

namespace Study

/-- An example claim: addition of natural numbers is commutative. -/
theorem add_comm_example (a b : Nat) : a + b = b + a := Nat.add_comm a b

end Study
