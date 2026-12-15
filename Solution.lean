-- SPDX-License-Identifier: Apache-2.0
module
public import Challenge

/-!
# Palomar Verified Solution — Game-Proof Specification Theory & Oscillation Dichotomy

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Solution

open GameProofSpec

theorem proof_naive_existential_spec_vacuous : Challenge.Spec_naive_existential_spec_vacuous :=
  naive_existential_spec_vacuous

theorem proof_finite_table_lookup_exploit : Challenge.Spec_finite_table_lookup_exploit :=
  fun M r fallback hfb => finite_table_lookup_exploit M r fallback hfb

theorem proof_allExprsLe_complete : Challenge.Spec_allExprsLe_complete :=
  fun B e he => allExprsLe_complete B e he

theorem proof_bounded_syntax_defeats_infinite_family :
    Challenge.Spec_bounded_syntax_defeats_infinite_family :=
  fun eval B F hdist => bounded_syntax_defeats_infinite_family eval B F hdist

theorem proof_classical_asymptotics_tiny_size : Challenge.Spec_classical_asymptotics_tiny_size :=
  classical_asymptotics_tiny_size

theorem proof_discrete_dim_resonance_exact_zero : Challenge.Spec_discrete_dim_resonance_exact_zero :=
  fun {_ _} hα hβ {_} hd => discrete_dim_resonance_exact_zero hα hβ hd

theorem proof_discrete_dim_antiresonance_exact_quarter_inv :
    Challenge.Spec_discrete_dim_antiresonance_exact_quarter_inv :=
  fun {_ _} hα hβ {_} hd => discrete_dim_antiresonance_exact_quarter_inv hα hβ hd

theorem proof_fixed_radix_literal_asymptotic_impossible :
    Challenge.Spec_fixed_radix_literal_asymptotic_impossible :=
  fun {_} hM {_} hlam_pos hlam_ne1 => fixed_radix_literal_asymptotic_impossible hM hlam_pos hlam_ne1

theorem proof_fixed_radix_log_asymptotic_succeeds :
    Challenge.Spec_fixed_radix_log_asymptotic_succeeds :=
  fun {_} hM => fixed_radix_log_asymptotic_succeeds hM

end Solution
