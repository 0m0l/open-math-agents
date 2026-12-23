import OMAStatements.S_mo_360481
import Mathlib
open OMA.S_mo_360481
namespace AGMProof
lemma step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ Real.sqrt (a*b) ∧ Real.sqrt (a*b) ≤ (a+b)/2 ∧ (a+b)/2 ≤ b := by
  have hb : 0 ≤ b := ha.trans hab
  have hs := Real.sqrt_nonneg (a*b)
  have he := Real.sq_sqrt (mul_nonneg ha hb)
  constructor
  · nlinarith [sq_nonneg (Real.sqrt (a*b)-a)]
  constructor
  · nlinarith [sq_nonneg (b-a)]
  · linarith
lemma bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ (bracket x y n).1 ∧ (bracket x y n).1 ≤ (bracket x y n).2 := by
  induction n with
  | zero => simp only [bracket]; exact ⟨le_min hx hy, min_le_max⟩
  | succ n ih =>
    have h := step ih.1 ih.2
    exact ⟨Real.sqrt_nonneg _, h.2.1⟩
lemma monoL {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Monotone (fun n => (bracket x y n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (step (bounds hx hy n).1 (bounds hx hy n).2).1
lemma monoU {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Antitone (fun n => (bracket x y n).2) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (step (bounds hx hy n).1 (bounds hx hy n).2).2.2
lemma cross {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : ℕ) :
    (bracket x y m).1 ≤ (bracket x y n).2 := by
  rcases le_total m n with h | h
  · exact (monoL hx hy h).trans (bounds hx hy n).2
  · exact (bounds hx hy m).2.trans (monoU hx hy h)
lemma sandwich {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).1 ≤ agm x y ∧ agm x y ≤ (bracket x y n).2 := by
  have hb : BddAbove (Set.range (fun n => (bracket x y n).1)) :=
    ⟨(bracket x y 0).2, by rintro _ ⟨m,rfl⟩; exact cross hx hy m 0⟩
  exact ⟨le_csSup hb (Set.mem_range_self n), csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨m,rfl⟩; exact cross hx hy m n)⟩
lemma gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).2 - (bracket x y n).1 ≤ (max x y-min x y)*(1/2:ℝ)^n := by
  induction n with
  | zero => simp [bracket]
  | succ n ih =>
    have h := (step (bounds hx hy n).1 (bounds hx hy n).2).1
    simp only [bracket, pow_succ]
    change (bracket x y n).1 ≤ Real.sqrt ((bracket x y n).1 * (bracket x y n).2) at h
    nlinarith
lemma close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {δ : ℝ} (hd : 0 < δ) :
    ∃ n, (bracket x y n).2 - (bracket x y n).1 < δ := by
  have ht : Filter.Tendsto (fun n : ℕ => (max x y-min x y)*(1/2:ℝ)^n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul (max x y-min x y)
  obtain ⟨n,hn⟩ := Filter.Eventually.exists (ht.eventually (gt_mem_nhds hd))
  exact ⟨n, (gap hx hy n).trans_lt hn⟩
lemma certificate {x y t ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |t-agm x y| < ε ↔ ∃ n, t-ε < (bracket x y n).1 ∧ (bracket x y n).2 < t+ε := by
  rw [abs_lt]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := close hx hy (show 0 < min (agm x y-(t-ε)) (t+ε-agm x y) by
      apply lt_min <;> linarith)
    have hs := sandwich hx hy n
    have h1 := hn.trans_le (min_le_left _ _)
    have h2 := hn.trans_le (min_le_right _ _)
    exact ⟨n, by constructor <;> linarith⟩
  · rintro ⟨n,h1,h2⟩
    have hs := sandwich hx hy n
    constructor <;> linarith
lemma diagonal {x : ℝ} (hx : 0 ≤ x) : agm x x = x := by
  have h := sandwich hx hx 0
  simp only [bracket, min_self, max_self] at h
  exact le_antisymm h.2 h.1
end AGMProof

theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
  intro b ε f p q he hp hq hpb hqb
  constructor
  · constructor
    · rintro ⟨a,d,c,e,ha,h⟩
      obtain ⟨n,hn⟩ := (AGMProof.certificate (x := (a:ℝ)/d) (y := (c:ℝ)/e)
        (by positivity) (by positivity)).mp h
      exact ⟨n,a,d,c,e,ha,hn⟩
    · rintro ⟨n,a,d,c,e,ha,hn⟩
      exact ⟨a,d,c,e,ha,(AGMProof.certificate (by positivity) (by positivity)).mpr ⟨n,hn⟩⟩
  · intro _ _
    rw [AGMProof.diagonal (by positivity), sub_self, abs_zero]
    exact he
