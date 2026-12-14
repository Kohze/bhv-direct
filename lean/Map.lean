import MapBase

open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section

namespace Direct
open MapConstruction

theorem exists_map {p : ℕ} (hp : p.Prime) {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∃ F : ℝ → ℝ, Scales p F δ a ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ L : ℕ, ∃ n : ℕ,
      L ≤ p^n ∧ ∃ j : ℕ, |F t - (j:ℝ)/(↑(p^n:ℕ):ℝ)| ≤
        1 / ((↑(p^n:ℕ):ℝ) * (↑(p^n:ℕ):ℝ)^δ) := by
  obtain ⟨T, hpw⟩ := make_tower hp hd ha
  refine ⟨T.limit, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (T.M 0 : ℝ)]
      with Q hQ hQ₀
    have hpos : 0 < Q := zero_lt_one.trans_le hQ
    have hbase : (T.M 0 : ℝ) ≤ Q^4 :=
      hQ₀.trans (le_self_pow₀ hQ (by decide : (4:ℕ) ≠ 0))
    obtain ⟨i, hi, hi'⟩ := T.straddle hbase
    have hC : (T.M i : ℝ)^(a/4) ≤ Q^a := by
      calc
        _ ≤ (Q^4)^(a/4) := Real.rpow_le_rpow (by positivity) hi (by positivity)
        _ = Q^a := by
          rw [← Real.rpow_natCast_mul hpos.le 4 (a/4)]
          norm_num
          rw [show 4 * (a / 4) = a by ring]
    refine ⟨T.M i, hpw i, T.pos i, hi, fun _ ht => T.cover ht i, ?_, ?_⟩
    · intro t ht u hu
      exact T.transfer ht.1 hu.1 i (by positivity) hC (cast_pos (T.pos i)) le_rfl
        (T.stage_gap i t u)
    · intro t ht u hu
      exact T.transfer ht.1 hu.1 (i+1) (by positivity)
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity) hi'.le
        (T.step_gap i (by positivity) (T.stage_gap i t u))
  · intro t ht L
    obtain ⟨n, hn⟩ := hpw L
    obtain ⟨j, _, hj⟩ := T.cover ht L
    refine ⟨n, ?_⟩
    rw [← hn]
    exact ⟨T.mono.id_le L, j, hj⟩

#print axioms Direct.exists_map
end Direct
