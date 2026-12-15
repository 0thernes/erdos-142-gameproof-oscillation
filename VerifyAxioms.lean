-- SPDX-License-Identifier: Apache-2.0
module
public import Solution
public import AdversarialTests

/-!
# Strict Axiom Audit — Game-Proof Specification Theory & Oscillation Dichotomy

All 9 Palomar solution theorems and 8 adversarial/non-vacuity tests must depend ONLY
on the 3 standard Lean 4 axioms: `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Solution.proof_naive_existential_spec_vacuous
#print axioms Solution.proof_finite_table_lookup_exploit
#print axioms Solution.proof_allExprsLe_complete
#print axioms Solution.proof_bounded_syntax_defeats_infinite_family
#print axioms Solution.proof_classical_asymptotics_tiny_size
#print axioms Solution.proof_discrete_dim_resonance_exact_zero
#print axioms Solution.proof_discrete_dim_antiresonance_exact_quarter_inv
#print axioms Solution.proof_fixed_radix_literal_asymptotic_impossible
#print axioms Solution.proof_fixed_radix_log_asymptotic_succeeds
#print axioms AdversarialTests.adv_floorLog_ternary_boundary
#print axioms AdversarialTests.adv_cantor_jump_concrete
#print axioms AdversarialTests.adv_const_one_smooth_adjacent
#print axioms AdversarialTests.adv_cantor_not_asymp_to_const_one
#print axioms AdversarialTests.adv_antiresonance_d1_asymmetry
#print axioms AdversarialTests.adv_resonance_d3_exact_zero
#print axioms AdversarialTests.adv_allExprsLe_nonempty_concrete
#print axioms AdversarialTests.adv_distinct_constants_family
#print axioms AdversarialTests.adv_bounded_syntax_defeats_constants
