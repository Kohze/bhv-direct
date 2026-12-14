import Specs

open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section

namespace Direct.MapConstruction

/-- Left endpoint of the mesh cell containing x. -/
def anchor (m : ℕ) (x : ℝ) : ℝ := (⌊x * m⌋₊ : ℝ) / m

/-- Compress each cell towards its left endpoint. -/
def compress (m : ℕ) (δ x : ℝ) : ℝ :=
  anchor m x + (x - anchor m x) / (m : ℝ)^δ

section
variable {m n : ℕ} {x y δ : ℝ}

lemma cast_pos (hm : 0 < m) : (0 : ℝ) < m := by exact_mod_cast hm

lemma factor (hm : 0 < m) (hd : 0 < δ) : 1 ≤ (m : ℝ)^δ :=
  Real.one_le_rpow (by exact_mod_cast show 1 ≤ m from hm) hd.le

lemma anchor_le (hm : 0 < m) (hx : 0 ≤ x) : anchor m x ≤ x := by
  exact (div_le_iff₀ (cast_pos hm)).mpr (Nat.floor_le (by positivity))

lemma cell_width (hm : 0 < m) (x : ℝ) : x - anchor m x ≤ 1 / (m : ℝ) := by
  rw [anchor, sub_le_iff_le_add, ← add_div, le_div_iff₀ (cast_pos hm), add_comm]
  exact (Nat.lt_floor_add_one _).le

lemma anchor_mono (m : ℕ) (hxy : x ≤ y) : anchor m x ≤ anchor m y := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity)))

lemma anchor_nested (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n)
    (hxy : anchor m x ≤ y) : anchor m x ≤ anchor n y := by
  obtain ⟨k, rfl⟩ := hmn
  have he : anchor m x * (↑(m * k) : ℝ) = ↑(⌊x * m⌋₊ * k) := by
    rw [anchor, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (cast_pos hm).ne']
  have hl := mul_le_mul_of_nonneg_right hxy (cast_pos hn).le
  rw [he] at hl
  change anchor m x ≤ (⌊y * ↑(m*k : ℕ)⌋₊ : ℝ) / ↑(m*k : ℕ)
  rw [le_div_iff₀ (cast_pos hn), he]
  exact Nat.cast_le.mpr (Nat.le_floor hl)

lemma compress_lower (hm : 0 < m) (δ : ℝ) (hx : 0 ≤ x) :
    anchor m x ≤ compress m δ x := by
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (anchor_le hm hx)) (by positivity))

lemma compress_upper (hm : 0 < m) (hd : 0 < δ) (hx : 0 ≤ x) :
    compress m δ x ≤ x := by
  have h := div_le_self (sub_nonneg.mpr (anchor_le hm hx)) (factor hm hd)
  unfold compress
  linarith

lemma compress_gap (hm : 0 < m) (hd : 0 < δ) (hxy : y ≤ x) :
    x - y ≤ (m : ℝ)^δ * (compress m δ x - compress m δ y) := by
  have hp : 0 < (m : ℝ)^δ := by positivity
  calc
    _ ≤ x - y + ((m : ℝ)^δ - 1) * (anchor m x - anchor m y) :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (factor hm hd))
        (sub_nonneg.mpr (anchor_mono m hxy)))
    _ = _ := by unfold compress; field_simp; ring

lemma compress_abs (hm : 0 < m) (hd : 0 < δ) (x y : ℝ) :
    |x - y| ≤ (m : ℝ)^δ * |compress m δ x - compress m δ y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (compress_gap hm hd h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · rw [abs_sub_comm, abs_sub_comm (compress _ _ _), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (compress_gap hm hd h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

end

structure Tower (δ a : ℝ) where
  M : ℕ → ℕ
  hd : 0 < δ
  ha : 0 < a
  pos : ∀ i, 0 < M i
  mono : StrictMono M
  nested : ∀ i j, i ≤ j → M i ∣ M j
  growth : ∀ i, (M i : ℝ)^(a/4) * (M i : ℝ)^δ ≤ (M (i+1) : ℝ)^(a/4)

lemma make_tower {p : ℕ} (hp : p.Prime) {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∃ T : Tower δ a, ∀ i, ∃ n : ℕ, T.M i = p ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((a/4 + δ) / (a/4))
  have hs : (0 : ℝ) < a/4 := by positivity
  have he := (div_lt_iff₀ hs).mp hN
  have hN' : 1 < N := by
    have : (1 : ℝ) < N := by
      apply lt_of_mul_lt_mul_right _ hs.le
      linarith
    exact_mod_cast this
  let M := fun i : ℕ => p ^ (N ^ i)
  have hM : ∀ i, 0 < M i := fun i => pow_pos hp.pos _
  have hmono : StrictMono M := fun _ _ hij =>
    Nat.pow_lt_pow_right hp.one_lt (Nat.pow_lt_pow_right hN' hij)
  have hnest : ∀ i j, i ≤ j → M i ∣ M j :=
    fun i j hij => pow_dvd_pow p (Nat.pow_le_pow_right (by omega) hij)
  have hg : ∀ i, (M i : ℝ)^(a/4) * (M i : ℝ)^δ ≤ (M (i+1) : ℝ)^(a/4) := by
    intro i
    have heq : M (i+1) = M i ^ N := by simp only [M, pow_succ N i, pow_mul]
    have hone : (1 : ℝ) ≤ M i := by exact_mod_cast show 1 ≤ M i from hM i
    rw [heq, Nat.cast_pow (M i) N, ← Real.rpow_natCast_mul (cast_pos (hM i)).le,
      ← Real.rpow_add (cast_pos (hM i))]
    exact Real.rpow_le_rpow_of_exponent_le hone he.le
  exact ⟨⟨M, hd, ha, hM, hmono, hnest, hg⟩, fun i => ⟨N ^ i, rfl⟩⟩

namespace Tower

variable {δ a : ℝ} (T : Tower δ a)

lemma straddle {X : ℝ} (hX : T.M 0 ≤ X) :
    ∃ i : ℕ, (T.M i : ℝ) ≤ X ∧ X < T.M (i+1) := by
  have hex : ∃ n : ℕ, X < (T.M n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt X
    exact ⟨n, hn.trans_le (Nat.cast_le.mpr (T.mono.id_le n))⟩
  have h := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => rw [he] at h; exact (not_lt.mpr hX h).elim
  | succ i =>
    rw [he] at h
    exact ⟨i, le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega)), h⟩

def stage : ℕ → ℝ → ℝ
  | 0, t => t
  | i+1, t => compress (T.M i) δ (stage i t)

def limit (t : ℝ) : ℝ := ⨅ i : ℕ, T.stage i t

lemma stage_nonneg {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : 0 ≤ T.stage i t := by
  induction i with
  | zero => exact ht
  | succ i ih =>
    rw [stage]
    exact le_trans (by unfold anchor; positivity) (compress_lower (T.pos i) δ ih)

lemma stage_anti {t : ℝ} (ht : 0 ≤ t) : Antitone (fun i => T.stage i t) := by
  apply antitone_nat_of_succ_le
  intro i
  exact compress_upper (T.pos i) T.hd (T.stage_nonneg ht i)

lemma limit_le {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : T.limit t ≤ T.stage i t := by
  refine ciInf_le ⟨0, ?_⟩ i
  rintro _ ⟨j, rfl⟩
  exact T.stage_nonneg ht j

lemma anchor_le_limit {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    anchor (T.M i) (T.stage i t) ≤ T.limit t := by
  apply le_ciInf
  intro j
  have hb := anchor_le (T.pos i) (T.stage_nonneg ht i)
  rcases le_total j i with h|h
  · exact hb.trans (T.stage_anti ht h)
  · induction j, h using Nat.le_induction with
    | base => exact hb
    | succ j hij ih =>
      exact (anchor_nested (T.pos i) (T.pos j) (T.nested i j hij) ih).trans
        (compress_lower (T.pos j) δ (T.stage_nonneg ht j))

lemma tail {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    |T.stage i t - T.limit t| ≤ 1 / (T.M i : ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (T.limit_le ht i))]
  exact (sub_le_sub_left (T.anchor_le_limit ht i) _).trans (cell_width (T.pos i) _)

lemma cover {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) :
    ∃ j : ℕ, j ≤ T.M i ∧
      |T.limit t - (j:ℝ)/T.M i| ≤ 1 / ((T.M i:ℝ)*(T.M i:ℝ)^δ) := by
  refine ⟨⌊T.stage i t * T.M i⌋₊, ?_, ?_⟩
  · have hs : T.stage i t ≤ 1 := (T.stage_anti ht.1 (Nat.zero_le i)).trans ht.2
    have h := Nat.floor_mono (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (T.M i)))
    simpa using h
  · change |T.limit t - anchor (T.M i) (T.stage i t)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (T.anchor_le_limit ht.1 i)), ← div_div]
    have h := T.limit_le ht.1 (i+1)
    rw [stage, compress] at h
    exact (sub_le_iff_le_add'.mpr h).trans
      (div_le_div_of_nonneg_right (cell_width (T.pos i) _) (by positivity))

lemma step_gap {C t u : ℝ} (i : ℕ) (hC : 0 ≤ C)
    (h : |t-u| ≤ C * |T.stage i t - T.stage i u|) :
    |t-u| ≤ C * (T.M i : ℝ)^δ * |T.stage (i+1) t - T.stage (i+1) u| := by
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (compress_abs (T.pos i) T.hd _ _) hC)

lemma stage_gap (i : ℕ) (t u : ℝ) :
    |t-u| ≤ (T.M i : ℝ)^(a/4) * |T.stage i t - T.stage i u| := by
  induction i with
  | zero =>
    exact le_mul_of_one_le_left (abs_nonneg _) (factor (T.pos 0) (by have := T.ha; positivity))
  | succ i ih =>
    exact (T.step_gap i (by positivity) ih).trans
      (mul_le_mul_of_nonneg_right (T.growth i) (abs_nonneg _))

lemma transfer {t u C D X : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (i : ℕ)
    (hC : 0 ≤ C) (hCD : C ≤ D) (hX : 0 < X) (hXM : X ≤ T.M i)
    (h : |t-u| ≤ C * |T.stage i t - T.stage i u|) :
    |t-u| ≤ D * (|T.limit t - T.limit u| + 2 / X) := by
  have ht' := (T.tail ht i).trans (one_div_le_one_div_of_le hX hXM)
  have hu' := (T.tail hu i).trans (one_div_le_one_div_of_le hX hXM)
  rw [abs_sub_comm] at hu'
  have h₁ := abs_sub_le (T.stage i t) (T.limit t) (T.stage i u)
  have h₂ := abs_sub_le (T.limit t) (T.limit u) (T.stage i u)
  apply h.trans
  apply mul_le_mul hCD _ (abs_nonneg _) (hC.trans hCD)
  rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]
  linarith

end Tower
end Direct.MapConstruction
