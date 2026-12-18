import OMAStatements.S_mo_209881

namespace OMA.S_mo_209881

abbrev P := sternBrocotPoint
noncomputable def V (n k : ℕ) : ℝ := (P n k).1 / ((P n k).2 : ℝ)
noncomputable def D (n k : ℕ) : ℝ := (k : ℝ) / 2^n

lemma Pe (n k : ℕ) : P (n+1) (2*k) = P n k := by
  have h : 2*k/2 = k := by omega
  simp [sternBrocotPoint, h]

lemma Po (n k : ℕ) : P (n+1) (2*k+1) =
    ((P n k).1 + (P n (k+1)).1, (P n k).2 + (P n (k+1)).2) := by
  have h : (2*k+1)/2 = k := by omega
  simp [sternBrocotPoint, h]

lemma evenOdd (k : ℕ) : ∃ j : ℕ, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩

lemma Ppos (n k : ℕ) : 0 < (P n k).2 := by
  induction n generalizing k with
  | zero => simp [sternBrocotPoint]
  | succ n ih =>
    obtain ⟨j, rfl | rfl⟩ := evenOdd k
    · rw [Pe]; exact ih _
    · rw [Po]; exact Nat.add_pos_left (ih _) _

lemma Pdet (n k : ℕ) : ((P n (k+1)).1 : ℝ) * (P n k).2 -
    ((P n k).1 : ℝ) * (P n (k+1)).2 = 1 := by
  induction n generalizing k with
  | zero => simp [sternBrocotPoint]
  | succ n ih =>
    obtain ⟨j, rfl | rfl⟩ := evenOdd k
    · rw [Po, Pe]; push_cast; linarith only [ih j]
    · rw [show 2*j+1+1 = 2*(j+1) by omega, Pe, Po]; push_cast; linarith only [ih j]

lemma Pg (n k : ℕ) : n+1 ≤ (P n k).2 * (P n (k+1)).2 := by
  induction n generalizing k with
  | zero => simp [sternBrocotPoint]
  | succ n ih =>
    obtain ⟨j, rfl | rfl⟩ := evenOdd k
    · rw [Po, Pe]; simp only [Nat.mul_add]
      have hb := Nat.mul_pos (Ppos n j) (Ppos n j)
      have hi := ih j
      omega
    · rw [show 2*j+1+1 = 2*(j+1) by omega, Pe, Po]; simp only [Nat.add_mul]
      have hb := Nat.mul_pos (Ppos n (j+1)) (Ppos n (j+1))
      have hi := ih j
      omega

lemma Vgap (n k : ℕ) : V n (k+1) - V n k =
    1 / (((P n k).2 : ℝ) * (P n (k+1)).2) := by
  have h₁ : 0 < ((P n k).2 : ℝ) := by exact_mod_cast Ppos n k
  have h₂ : 0 < ((P n (k+1)).2 : ℝ) := by exact_mod_cast Ppos n (k+1)
  unfold V
  field_simp
  linarith only [Pdet n k]

lemma Vmono (n : ℕ) : StrictMono (V n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := Vgap n k
  have hp : 0 < (((P n k).2 : ℝ) * (P n (k+1)).2) := by
    exact_mod_cast Nat.mul_pos (Ppos n k) (Ppos n (k+1))
  linarith [one_div_pos.mpr hp]

lemma Vwidth (n k : ℕ) : V n (k+1) - V n k ≤ 1 / ((n:ℝ)+1) := by
  rw [Vgap]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Pg n k

lemma Vzero (n : ℕ) : V n 0 = 0 := by
  induction n with
  | zero => simp [V, sternBrocotPoint]
  | succ n ih =>
    have h : P (n+1) 0 = P n 0 := Pe n 0
    simpa only [V, h] using ih

lemma Vlast (n : ℕ) : V n (2^n) = 1 := by
  induction n with
  | zero => simp [V, sternBrocotPoint]
  | succ n ih => simpa only [V, pow_succ', Pe] using ih

lemma Dmono (n : ℕ) : StrictMono (D n) := by
  intro k j hj
  exact div_lt_div_of_pos_right (by exact_mod_cast hj) (by positivity)

lemma De (n k : ℕ) : D (n+1) (2*k) = D n k := by
  simp [D, pow_succ, mul_comm (2:ℝ), mul_div_mul_right]

lemma Dwidth (n k : ℕ) : D n (k+1)-D n k ≤ 1 / ((n:ℝ)+1) := by
  have h : n+1 ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hd : D n (k+1)-D n k = 1 / 2^n := by
    simp only [D, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  rw [hd]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast h

lemma Pleft (n k : ℕ) (hk : k ≤ 2^n) : P (n+1) k = ((P n k).1, (P n k).1 + (P n k).2) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 ∨ k = 1 := by norm_num at hk; omega
    rcases this with rfl|rfl <;> decide
  | succ n ih =>
    rw [pow_succ] at hk
    obtain ⟨j, rfl | rfl⟩ := evenOdd k
    · rw [Pe, Pe, ih j (by omega)]
    · have h₁ := ih j (by omega)
      have h₂ := ih (j+1) (by omega)
      rw [Po, Po, h₁, h₂]
      simp only [Prod.mk.injEq, true_and]
      omega

lemma Preflect (n k : ℕ) (hk : k ≤ 2^n) :
    (P n (2^n-k)).1 + (P n k).1 = (P n k).2 ∧ (P n (2^n-k)).2 = (P n k).2 := by
  induction n generalizing k with
  | zero =>
    have : k = 0 ∨ k = 1 := by norm_num at hk; omega
    rcases this with rfl|rfl <;> decide
  | succ n ih =>
    rw [pow_succ] at hk ⊢
    obtain ⟨j, rfl | rfl⟩ := evenOdd k
    · rw [show 2^n*2-2*j = 2*(2^n-j) by omega, Pe, Pe]
      exact ih j (by omega)
    · have h₁ := ih j (by omega)
      have h₂ := ih (j+1) (by omega)
      rw [show 2^n*2-(2*j+1) = 2*(2^n-(j+1))+1 by omega, Po, Po,
        show 2^n-(j+1)+1 = 2^n-j by omega]
      constructor <;> omega

noncomputable def leftMap (x : ℝ) := x / (1+x)

lemma Vleft (n k : ℕ) (hk : k ≤ 2^n) : V (n+1) k = leftMap (V n k) := by
  have hq : 0 < ((P n k).2 : ℝ) := by exact_mod_cast Ppos n k
  have hp : 0 ≤ ((P n k).1 : ℝ) := by positivity
  have hqp : 0 < ((P n k).1 : ℝ) + (P n k).2 := by linarith
  have hpq : 0 < 1 + ((P n k).1 : ℝ) / (P n k).2 := by positivity
  simp only [V, Pleft n k hk, leftMap, Nat.cast_add]
  field_simp
  ring

lemma Vreflect (n k : ℕ) (hk : k ≤ 2^n) : V n (2^n-k) = 1 - V n k := by
  obtain ⟨h₁,h₂⟩ := Preflect n k hk
  have hq : 0 < ((P n k).2 : ℝ) := by exact_mod_cast Ppos n k
  have h : ((P n (2^n-k)).1 : ℝ) + (P n k).1 = (P n k).2 := by exact_mod_cast h₁
  simp only [V, h₂]
  field_simp
  linarith

lemma Dreflect (n k : ℕ) (hk : k ≤ 2^n) : D n (2^n-k) = 1 - D n k := by
  simp [D, Nat.cast_sub hk, sub_div]

lemma Dleft (n k : ℕ) : D (n+1) k = D n k / 2 := by rw [D, D, pow_succ, div_div]

structure Grid where
  val : ℕ → ℕ → ℝ
  mono : ∀ n, StrictMono (val n)
  zero : ∀ n, val n 0 = 0
  last : ∀ n, val n (2^n) = 1
  even : ∀ n k, val (n+1) (2*k) = val n k
  gap : ∀ n k, val n (k+1) - val n k ≤ 1 / ((n:ℝ)+1)

noncomputable def vg : Grid := ⟨V, Vmono, Vzero, Vlast, fun n k => by simp only [V, Pe], Vwidth⟩
noncomputable def dg : Grid := ⟨D, Dmono, fun n => by simp [D], fun n => by simp [D], De, Dwidth⟩

lemma Grid.mem (f : Grid) (n k : ℕ) (hk : k ≤ 2^n) : f.val n k ∈ unitInterval := by
  constructor
  · simpa only [f.zero] using (f.mono n).monotone (Nat.zero_le k)
  · simpa only [f.last] using (f.mono n).monotone hk

lemma Grid.dense (f : Grid) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    ∃ n k : ℕ, k ≤ 2^n ∧ x < f.val n k ∧ f.val n k < y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(y-x))
  have he : 1 / ((n:ℝ)+1) < y-x := by
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ (sub_pos.mpr hxy)).1 hn
    nlinarith
  have ex : ∃ k : ℕ, x < f.val n k := ⟨2^n, by rw [f.last]; linarith⟩
  have hle : Nat.find ex ≤ 2^n := Nat.find_min' ex (by rw [f.last]; linarith)
  have hf := Nat.find_spec ex
  cases hk : Nat.find ex with
  | zero => rw [hk, f.zero] at hf; linarith
  | succ k =>
    have hl : f.val n k ≤ x := le_of_not_gt (Nat.find_min ex (by omega))
    have hg := f.gap n k
    exact ⟨n, k+1, by omega, by simpa [hk] using hf, by linarith⟩

lemma gridLift (f g : Grid) (n m k : ℕ) (hk : k ≤ 2^n) (hn : n ≤ m) :
    ∃ j ≤ 2^m, f.val m j = f.val n k ∧ g.val m j = g.val n k := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨k, hk, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨j, hj, hf, hg⟩ := ih
    exact ⟨2*j, by rw [pow_succ]; omega, (f.even _ _).trans hf, (g.even _ _).trans hg⟩

lemma gridCmp (f g : Grid) (n k m j : ℕ) (hk : k ≤ 2^n) (hj : j ≤ 2^m) :
    f.val n k ≤ f.val m j ↔ g.val n k ≤ g.val m j := by
  let N := max n m
  obtain ⟨a, _, hfa, hga⟩ := gridLift f g n N k hk (le_max_left _ _)
  obtain ⟨b, _, hfb, hgb⟩ := gridLift f g m N j hj (le_max_right _ _)
  rw [← hfa, ← hga, ← hfb, ← hgb, (f.mono N).le_iff_le, (g.mono N).le_iff_le]

def Align (f g : Grid) (x y : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ 2^n → (f.val n k ≤ x ↔ g.val n k ≤ y) ∧ (x ≤ f.val n k ↔ y ≤ g.val n k)

lemma Align.swap {f g : Grid} {x y : ℝ} (h : Align f g x y) : Align g f y x :=
  fun n k hk => ⟨(h n k hk).1.symm, (h n k hk).2.symm⟩

lemma align_unique (f g : Grid) {x y z : ℝ} (hy : y ∈ unitInterval) (hz : z ∈ unitInterval)
    (h : Align f g x y) (h' : Align f g x z) : y = z := by
  rcases lt_trichotomy y z with hl|he|hl
  · obtain ⟨n,k,hk,ha,hb⟩ := g.dense hy.1 hz.2 hl
    exact (not_le_of_gt ha ((h n k hk).1.mp ((h' n k hk).1.mpr hb.le))).elim
  · exact he
  · obtain ⟨n,k,hk,ha,hb⟩ := g.dense hz.1 hy.2 hl
    exact (not_le_of_gt ha ((h' n k hk).1.mp ((h n k hk).1.mpr hb.le))).elim

def cut (f g : Grid) (x : ℝ) : Set ℝ := {z | ∃ n k : ℕ, k ≤ 2^n ∧ f.val n k ≤ x ∧ z = g.val n k}

noncomputable def transGrid (f g : Grid) (x : ℝ) : ℝ := sSup (cut f g x)

lemma transGrid_spec (f g : Grid) {x : ℝ} (hx : x ∈ unitInterval) :
    transGrid f g x ∈ unitInterval ∧ Align f g x (transGrid f g x) := by
  have hz : (0:ℝ) ∈ cut f g x := ⟨0, 0, by decide, by simpa only [f.zero] using hx.1, (g.zero _).symm⟩
  have hu : ∀ z ∈ cut f g x, z ≤ 1 := by
    rintro z ⟨n,k,hk,_,rfl⟩
    exact (g.mem _ _ hk).2
  have hb : BddAbove (cut f g x) := ⟨1, hu⟩
  have upper : ∀ n k, k ≤ 2^n → x ≤ f.val n k → transGrid f g x ≤ g.val n k := by
    intro n k hk hh
    apply csSup_le ⟨0,hz⟩
    rintro z ⟨m,j,hj,hxj,rfl⟩
    exact (gridCmp f g m j n k hj hk).mp (hxj.trans hh)
  have lower : ∀ n k, k ≤ 2^n → f.val n k ≤ x → g.val n k ≤ transGrid f g x := by
    intro n k hk hh
    exact le_csSup hb ⟨n,k,hk,hh,rfl⟩
  refine ⟨⟨le_csSup hb hz, csSup_le ⟨0,hz⟩ hu⟩, ?_⟩
  intro n k hk
  constructor
  · refine ⟨lower n k hk, fun h => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨m,j,hj,ha,hc⟩ := f.dense hx.1 (f.mem _ _ hk).2 hlt
    have he := (gridCmp f g n k m j hk hj).not.mp hc.not_ge
    exact he (h.trans (upper m j hj ha.le))
  · refine ⟨upper n k hk, fun h => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨m,j,hj,ha,hc⟩ := f.dense (f.mem _ _ hk).1 hx.2 hlt
    have he := (gridCmp f g m j n k hj hk).not.mp ha.not_ge
    exact he ((lower m j hj hc.le).trans h)

lemma transGrid_zero (f g : Grid) : transGrid f g 0 = 0 := by
  obtain ⟨hm, ha⟩ := transGrid_spec f g (x := 0) (by norm_num : (0:ℝ) ∈ unitInterval)
  have hh := (ha 0 0 (by decide)).2.mp (by rw [f.zero])
  rw [g.zero] at hh
  exact le_antisymm hh hm.1

lemma transGrid_one (f g : Grid) : transGrid f g 1 = 1 := by
  obtain ⟨hm, ha⟩ := transGrid_spec f g (x := 1) (by norm_num : (1:ℝ) ∈ unitInterval)
  have hh := (ha 0 (2^0) le_rfl).1.mp (by rw [f.last])
  rw [g.last] at hh
  exact le_antisymm hm.2 hh

lemma leftMap_cmp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : leftMap x ≤ leftMap y ↔ x ≤ y := by
  unfold leftMap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

lemma leftMap_range {x : ℝ} (hx : x ∈ unitInterval) : leftMap x ∈ Set.Icc 0 (1/2) := by
  have h0 : 0 ≤ x := hx.1
  have h1 : x ≤ 1 := hx.2
  unfold leftMap
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩

lemma flip_mem {x : ℝ} (hx : x ∈ unitInterval) : 1-x ∈ unitInterval :=
  ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩

lemma align_flip (f g : Grid)
    (hf : ∀ n k, k ≤ 2^n → f.val n (2^n-k) = 1-f.val n k)
    (hg : ∀ n k, k ≤ 2^n → g.val n (2^n-k) = 1-g.val n k)
    {x y : ℝ} (h : Align f g x y) : Align f g (1-x) (1-y) := by
  intro n k hk
  have hh := h n (2^n-k) (by omega)
  rw [hf n k hk, hg n k hk] at hh
  constructor
  · simpa only [le_sub_comm] using hh.2
  · simpa only [sub_le_comm] using hh.1

lemma align_left (f g : Grid)
    (hf : ∀ n k, k ≤ 2^n → f.val (n+1) k = leftMap (f.val n k))
    (hg : ∀ n k, k ≤ 2^n → g.val (n+1) k = g.val n k / 2)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (h : Align f g x y) :
    Align f g (leftMap x) (y/2) := by
  have hh (n k : ℕ) (hk : k ≤ 2^(n+1)) :
      (f.val (n+1) k ≤ leftMap x ↔ g.val (n+1) k ≤ y/2) ∧
      (leftMap x ≤ f.val (n+1) k ↔ y/2 ≤ g.val (n+1) k) := by
    by_cases hk' : k ≤ 2^n
    · have ha := (f.mem n k hk').1
      have hb (a b : ℝ) : a / 2 ≤ b / 2 ↔ a ≤ b := by constructor <;> intro h <;> linarith
      rw [hf n k hk', hg n k hk', leftMap_cmp ha hx.1, leftMap_cmp hx.1 ha, hb, hb]
      exact h n k hk'
    · have hf' := (f.mono (n+1)) (lt_of_not_ge hk')
      have hg' := (g.mono (n+1)) (lt_of_not_ge hk')
      rw [hf n _ le_rfl, f.last, leftMap] at hf'
      rw [hg n _ le_rfl, g.last] at hg'
      have hx' := (leftMap_range hx).2
      have hy' := hy.2
      norm_num at hf'
      constructor <;> constructor <;> intro hh <;> linarith
  intro n k hk
  cases n with
  | zero =>
    have hz := hh 0 (2*k) (by simp at hk ⊢; omega)
    simpa only [f.even, g.even] using hz
  | succ n => exact hh n k hk

noncomputable abbrev F := transGrid vg dg

lemma F_range (x : ℝ) (hx : x ∈ unitInterval) : F x ∈ unitInterval := (transGrid_spec vg dg hx).1

lemma F_left (x : ℝ) (hx : x ∈ unitInterval) : F (leftMap x) = F x / 2 := by
  have h := transGrid_spec vg dg hx
  have hl := leftMap_range hx
  have hs := transGrid_spec vg dg (x := leftMap x) ⟨hl.1, hl.2.trans (by norm_num)⟩
  have h0 := h.1.1
  have h1 := h.1.2
  exact align_unique vg dg hs.1 ⟨by linarith, by linarith⟩ hs.2
    (align_left vg dg Vleft (fun n k _ => Dleft n k) hx h.1 h.2)

lemma F_flip (x : ℝ) (hx : x ∈ unitInterval) : F (1-x) = 1-F x := by
  have h := transGrid_spec vg dg hx
  have hr := transGrid_spec vg dg (flip_mem hx)
  exact align_unique vg dg hr.1 (flip_mem h.1) hr.2 (align_flip vg dg Vreflect Dreflect h.2)

open scoped BigOperators
open GenContFract

lemma cfFr {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Int.fract x = x := by
  rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨h0,h1⟩]; simp

noncomputable abbrev A (x : ℝ) (i : ℕ) := (GenContFract.of x).s.get? i
noncomputable abbrev M (x : ℝ) := Nat.floor (x⁻¹)
noncomputable abbrev tailX (x : ℝ) := Int.fract (x⁻¹)

lemma cfHead {x : ℝ} (hx : 0 < x) (hx' : x < 1) : A x 0 = some ⟨1, (⌊x⁻¹⌋ : ℝ)⟩ := by
  have h := cfFr hx.le hx'
  have hn : Int.fract x ≠ 0 := by rw [h]; exact hx.ne'
  change (GenContFract.of x).s.head = _
  simpa only [h] using of_s_head hn

lemma cfSame {v w : ℝ} (h : Int.fract v = Int.fract w) (i : ℕ) : A v i = A w i := by
  cases i with
  | zero =>
    by_cases hz : Int.fract v = 0
    · have aux (z : ℝ) (hh : Int.fract z = 0) : A z 0 = none := by
        rw [show A z 0 = _ from of_s_head_aux z]
        rw [IntFractPair.stream_eq_none_of_fr_eq_zero (IntFractPair.stream_zero z) hh]
        rfl
      rw [aux v hz, aux w (h.symm.trans hz)]
    · have hz' : Int.fract w ≠ 0 := by rwa [← h]
      exact (of_s_head hz).trans (by rw [h]; exact (of_s_head hz').symm)
  | succ i => simp only [A, of_s_succ, h]

lemma cfTail {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (i : ℕ) : A x (i+1) = A (tailX x) i := by
  change (GenContFract.of x).s.get? (i+1) = _
  rw [of_s_succ, cfFr hx hx']
  exact cfSame (Int.fract_fract _).symm i

noncomputable def digits (x : ℝ) (i : ℕ) : ℕ := ((A x i).map (fun p => Nat.floor p.b)).getD 0
noncomputable def termCF (x : ℝ) (i : ℕ) : ℝ :=
  match A x i with
  | none => 0
  | some _ => (-1 : ℝ)^i * 2 / (2 : ℝ)^(∑ j ∈ Finset.range (i+1), digits x j)

lemma digitHead {x : ℝ} (hx : 0 < x) (hx' : x < 1) : digits x 0 = M x := by
  simp only [digits, cfHead hx hx', Option.map_some, Option.getD_some, ← Int.floor_toNat, Int.floor_intCast, M]

lemma termCF_zero (i : ℕ) : termCF 0 i = 0 := by
  have h : (GenContFract.of (0:ℝ)).s = Stream'.Seq.nil := by simpa using of_s_of_int ℝ 0
  simp [termCF, A, h]

lemma termCF_head {x : ℝ} (hx : 0 < x) (hx' : x < 1) : termCF x 0 = 2 / 2^M x := by
  simp [termCF, cfHead hx hx', digitHead hx hx']

lemma termCF_tail {x : ℝ} (hx : 0 < x) (hx' : x < 1) (i : ℕ) :
    termCF x (i+1) = -termCF (tailX x) i / 2^M x := by
  have hd (j : ℕ) : digits x (j+1) = digits (tailX x) j := by simp only [digits, cfTail hx.le hx']
  have hs : (∑ j ∈ Finset.range (i+1+1), digits x j) =
      (∑ j ∈ Finset.range (i+1), digits (tailX x) j) + M x := by
    rw [Finset.sum_range_succ', digitHead hx hx']; simp only [hd]
  unfold termCF
  rw [cfTail hx.le hx', hs]
  cases A (tailX x) i <;> simp [pow_succ, pow_add, div_div, neg_div]

lemma Mpos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 1 ≤ M x := by
  apply (Nat.le_floor_iff (by positivity)).2
  simpa using (one_le_inv₀ hx).2 hx'.le

lemma Mpow {x : ℝ} (hx : 0 < x) (hx' : x < 1) : (2:ℝ) ≤ 2^M x := by
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Mpos hx hx')

lemma halfBound {x a : ℝ} (hx : 0 < x) (hx' : x < 1) (ha : 0 ≤ a) :
    a / 2^M x ≤ a * (1/2) := by
  rw [← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left ha (by norm_num) (Mpow hx hx')

lemma tail_mem (x : ℝ) : tailX x ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma func_recur {x : ℝ} (hx : 0 < x) (hx' : x < 1) : F x = (2 - F (tailX x)) / 2^M x := by
  have he (m : ℕ) {t : ℝ} (ht : t ∈ unitInterval) :
      F (1 / (↑(m+1) + t)) = (2-F t) / 2^(m+1) := by
    have ht' : 0 ≤ t := ht.1
    induction m with
    | zero =>
      have h : 1/(1+t) = 1 - leftMap t := by
        unfold leftMap
        field_simp
        ring
      have hmem : leftMap t ∈ unitInterval := ⟨(leftMap_range ht).1, (leftMap_range ht).2.trans (by norm_num)⟩
      simp only [Nat.zero_add, Nat.cast_one, pow_one, h, F_flip _ hmem, F_left _ ht]
      ring
    | succ m ih =>
      have hd : 0 < ((↑(m+1) : ℝ) + t) := by positivity
      have hv : (1/(↑(m+1)+t) : ℝ) ∈ unitInterval := by
        refine ⟨by positivity, (div_le_iff₀ hd).2 ?_⟩
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have h : (1/(↑(m+1+1)+t):ℝ) = leftMap (1/(↑(m+1)+t)) := by
        unfold leftMap
        push_cast
        field_simp
        ring
      rw [h, F_left _ hv, ih, div_div, pow_succ (2:ℝ) (m+1)]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := Mpos hx hx'; omega : M x ≠ 0)
  have hv : x⁻¹ = (M x : ℝ) + tailX x := by
    have hh : 0 ≤ (⌊x⁻¹⌋ : ℤ) := Int.floor_nonneg.mpr (by positivity)
    have hc : ((⌊x⁻¹⌋ : ℤ).toNat : ℝ) = (⌊x⁻¹⌋ : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hh
    simp only [M, ← Int.floor_toNat, hc, tailX, Int.fract]
    ring
  have hxv : x = 1 / (↑(m+1)+tailX x) := by
    rw [← show M x = m+1 from hm, ← hv, one_div, inv_inv]
  have hy := he m (show tailX x ∈ unitInterval from ⟨(tail_mem x).1,(tail_mem x).2.le⟩)
  rw [hm, ← hy, ← hxv]

lemma termCF_bound (i : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) : |termCF x i| ≤ (1/2 : ℝ)^i := by
  induction i generalizing x with
  | zero =>
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp [termCF_zero]
    · rw [termCF_head h hx.2, abs_of_nonneg (by positivity), pow_zero, div_le_iff₀ (by positivity), one_mul]
      exact Mpow h hx.2
  | succ i ih =>
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp [termCF_zero]
    · rw [termCF_tail h hx.2, abs_div, abs_neg, abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) _), pow_succ]
      calc
        _ ≤ (1/2 : ℝ)^i / 2^M x := div_le_div_of_nonneg_right (ih (tail_mem x)) (by positivity)
        _ ≤ _ := halfBound h hx.2 (by positivity)

lemma cfSeries {x : ℝ} (hx : 0 < x) (hx' : x < 1) : questionMark x = F x := by
  have err (n : ℕ) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
      |F z - ∑ i ∈ Finset.range n, termCF z i| ≤ (1/2 : ℝ)^n := by
    induction n generalizing z with
    | zero =>
      have h := F_range z ⟨hz.1, hz.2.le⟩
      simpa [abs_of_nonneg h.1] using h.2
    | succ n ih =>
      rcases hz.1.eq_or_lt with h|h
      · subst z; simp [transGrid_zero, termCF_zero]
      · rw [Finset.sum_range_succ', termCF_head h hz.2]
        have hs : (∑ i ∈ Finset.range n, termCF z (i+1)) =
            -(∑ i ∈ Finset.range n, termCF (tailX z) i)/2^M z := by
          simp only [termCF_tail h hz.2]
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
        rw [hs]
        have he : F z - (-(∑ i ∈ Finset.range n, termCF (tailX z) i)/2^M z + 2/2^M z) =
            -(F (tailX z) - ∑ i ∈ Finset.range n, termCF (tailX z) i)/2^M z := by
          conv_lhs => rw [func_recur h hz.2]
          ring
        rw [he, abs_div, abs_neg, abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) _), pow_succ]
        calc
          _ ≤ (1/2 : ℝ)^n / 2^M z := div_le_div_of_nonneg_right (ih (tail_mem z)) (by positivity)
          _ ≤ _ := halfBound h hz.2 (by positivity)
  have hs : Summable (termCF x) := by
    apply Summable.of_norm_bounded (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1))
    intro i
    simpa only [Real.norm_eq_abs] using termCF_bound i ⟨hx.le,hx'⟩
  have ht : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, termCF x i) Filter.atTop (nhds (F x)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)) e he
    refine ⟨N, fun n hn => ?_⟩
    have hp : (1/2:ℝ)^n < e := by simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n)] using hN n hn
    rw [dist_comm, Real.dist_eq]
    exact (err n ⟨hx.le,hx'⟩).trans_lt hp
  unfold questionMark
  rw [if_neg (not_or.mpr ⟨hx.not_ge, hx'.not_ge⟩)]
  exact tendsto_nhds_unique hs.tendsto_sum_tsum_nat ht

lemma question_eq {x : ℝ} (hx : x ∈ unitInterval) : questionMark x = F x := by
  rcases hx.1.eq_or_lt with h|h
  · subst x
    rw [questionMark, if_pos (Or.inl le_rfl)]
    exact (transGrid_zero vg dg).symm
  rcases hx.2.eq_or_lt with h'|h'
  · subst x
    rw [questionMark, if_pos (Or.inr le_rfl)]
    exact (transGrid_one vg dg).symm
  exact cfSeries h h'

lemma box_eq {x : ℝ} (hx : x ∈ unitInterval) : conwayBox x = transGrid dg vg x := by
  rcases hx.1.eq_or_lt with h|h
  · subst x; rw [conwayBox, if_pos (Or.inl le_rfl), transGrid_zero]
  rcases hx.2.eq_or_lt with h'|h'
  · subst x; rw [conwayBox, if_pos (Or.inr le_rfl), transGrid_one]
  rw [conwayBox, if_neg (not_or.mpr ⟨h.not_ge,h'.not_ge⟩)]
  let j (n : ℕ) := Nat.floor ((2:ℝ)^n*x)
  have hj (n : ℕ) : (j n : ℝ) ≤ (2:ℝ)^n*x := Nat.floor_le (by positivity)
  have hk (n : ℕ) : j n ≤ 2^n := by
    exact_mod_cast (hj n).trans (mul_le_of_le_one_right (by positivity) hx.2)
  have hd (n : ℕ) : D n (j n) ≤ x := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [mul_comm] using hj n
  have hle (n k : ℕ) (hb : D n k ≤ x) : k ≤ j n := by
    apply (Nat.le_floor_iff (by positivity)).2
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).1 hb
  let S := cut dg vg x
  let T : Set ℝ := Set.range fun n : ℕ => V n (j n)
  change sSup T = sSup S
  have hts : T ⊆ S := by
    rintro z ⟨n,rfl⟩
    exact ⟨n,j n,hk n,hd n,rfl⟩
  have hT : T.Nonempty := ⟨_,⟨0,rfl⟩⟩
  have hS : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro z ⟨n,k,h,_,rfl⟩
    exact (vg.mem n k h).2
  apply le_antisymm (csSup_le_csSup hS hT hts)
  apply csSup_le (hT.mono hts)
  rintro z ⟨n,k,_,hl,rfl⟩
  exact ((Vmono n).monotone (hle n k hl)).trans (le_csSup (hS.mono hts) ⟨n,rfl⟩)

lemma box_spec {x : ℝ} (hx : x ∈ unitInterval) : conwayBox x ∈ unitInterval ∧ Align dg vg x (conwayBox x) := by
  rw [box_eq hx]
  exact transGrid_spec dg vg hx

lemma qm_spec {x : ℝ} (hx : x ∈ unitInterval) : questionMark x ∈ unitInterval ∧ Align vg dg x (questionMark x) := by
  rw [question_eq hx]
  exact transGrid_spec vg dg hx

lemma q_box {x : ℝ} (hx : x ∈ unitInterval) : questionMark (conwayBox x) = x := by
  have b := box_spec hx
  have q := qm_spec b.1
  exact align_unique vg dg q.1 hx q.2 b.2.swap

lemma box_q {x : ℝ} (hx : x ∈ unitInterval) : conwayBox (questionMark x) = x := by
  have q := qm_spec hx
  have b := box_spec q.1
  exact align_unique dg vg b.1 hx b.2 q.2.swap

end OMA.S_mo_209881

open OMA.S_mo_209881

theorem OMA.solution : type_of% @OMA.S_mo_209881.main := by
  let I := OMA.S_mo_209881.unitInterval
  have h (n : ℕ) : boxSet n = I ∩ Set.preimage (Nat.iterate questionMark n) dyadics := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [boxSet, ih]
      ext x
      change (∃ y, (y ∈ I ∧ (questionMark^[n]) y ∈ dyadics) ∧ conwayBox y = x) ↔
        (x ∈ I ∧ (questionMark^[n+1]) x ∈ dyadics)
      rw [Function.iterate_succ_apply]
      constructor
      · rintro ⟨y,⟨hy,hh⟩,rfl⟩
        exact ⟨(box_spec hy).1, by rwa [q_box hy]⟩
      · rintro ⟨hx,hh⟩
        exact ⟨questionMark x,⟨(qm_spec hx).1,hh⟩,box_q hx⟩
  refine ⟨h, ?_⟩
  change I \ (⋃ n : ℕ, boxSet n) = {x : ℝ | x ∈ I ∧ ∀ n : ℕ, (questionMark^[n]) x ∉ dyadics}
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, h, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_exists]
  by_cases hx : x ∈ I <;> simp [hx]
