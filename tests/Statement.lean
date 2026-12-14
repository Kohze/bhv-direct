import BHV

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Check

/-- Supremum in the signed extended reals, including all negative exponents. -/
def exactOrder (w : ℕ → ℝ) (x : ℝ) : EReal :=
  sSup ((fun v : ℝ => (v : EReal)) '' {v : ℝ | {q : ℕ | 0 < q ∧
    w q * |(q:ℝ)*x - round ((q:ℝ)*x)| ≤ (q:ℝ)^(-v)}.Infinite})

theorem compare_sup (D : Set ℝ) (h : 0 ∈ D) :
    sSup ((fun v : ℝ => (v : EReal)) '' D) =
      ((sSup (ENNReal.ofReal '' D) : ℝ≥0∞) : EReal) := by
  let R := sSup ((fun v : ℝ => (v : EReal)) '' D)
  have he (v : ℝ) (hv : v ∈ D) : (v : EReal) ≤ R :=
    le_sSup (mem_image_of_mem _ hv)
  have hr : 0 ≤ R := by simpa using he 0 h
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨v,hv,rfl⟩
    have hh := EReal.coe_ennreal_strictMono.monotone
      (show ENNReal.ofReal v ≤ sSup (ENNReal.ofReal '' D) from
        le_sSup (mem_image_of_mem _ hv))
    rw [EReal.coe_ennreal_ofReal] at hh
    exact (EReal.coe_le_coe_iff.mpr (le_max_left v 0)).trans hh
  · change _ ≤ R
    have hh : sSup (ENNReal.ofReal '' D) ≤ R.toENNReal := by
      apply sSup_le
      rintro _ ⟨v,hv,rfl⟩
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp
        (by rw [EReal.coe_ennreal_ofReal,EReal.coe_toENNReal hr]; exact max_le (he v hv) hr)
    exact (EReal.coe_ennreal_strictMono.monotone hh).trans_eq (EReal.coe_toENNReal hr)

theorem comparison (x : ℝ) (w : ℕ → ℝ) (hw : ∀ q, w q ≤ 1) :
    exactOrder w x = (Direct.tau w x : EReal) := by
  apply compare_sup
  apply Set.infinite_of_forall_exists_gt
  intro L
  refine ⟨L+1,⟨by omega,?_⟩,by omega⟩
  rw [neg_zero,Real.rpow_zero]
  have hu := mul_le_mul_of_nonneg_right (hw (L+1)) (abs_nonneg ((↑(L+1:ℕ):ℝ)*x -
    round ((↑(L+1:ℕ):ℝ)*x)))
  rw [one_mul] at hu
  exact hu.trans ((abs_sub_round _).trans (by norm_num))

theorem signed_statement (p : ℕ) (hp : p.Prime) :
    dimH {x : ℝ | exactOrder (fun _ => 1) x <
      exactOrder (fun q : ℕ => (padicNorm p (q : ℚ) : ℝ)) x} = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hw (q : ℕ) : (padicNorm p (q:ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast padicNorm.of_nat (p := p) q
  simp only [comparison _ _ hw, comparison _ (fun _ => (1:ℝ)) (fun _ => le_rfl),
    EReal.coe_ennreal_lt_coe_ennreal_iff]
  exact Direct.bhv p hp

#print axioms Check.signed_statement
end Check
