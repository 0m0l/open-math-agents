import OMAStatements.S_mo_506738

-- Problem: mo-506738
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Set Filter Topology

namespace OMA.CantorCircle

-- The exclusive-domain argument of Jiang, Li, and Xi, arXiv:2610.29793, Section 2.
inductive Quad where
  | ll | lh | hl | hh
  deriving DecidableEq

open Quad

noncomputable section

def Quad.flip : Quad → Quad
  | ll => hh | lh => hl | hl => lh | hh => ll

def Quad.val (r : ℝ) : Quad → ℝ
  | ll => 0 | lh => 1 | hl => r | hh => r + 1

def Quad.lo (r : ℝ) : Quad → ℝ
  | ll => 0 | lh => (r+1)/6 | hl => (r+3)/6 | hh => (3*r+1)/6

def Quad.hi (r : ℝ) : Quad → ℝ
  | ll => 1/3 | lh => r/3 | hl => (r+1)/3 | hh => (r+1)/2

def eps : ℝ := 1/100000

structure Tape (r : ℝ) where
  t : ℕ → ℝ
  c : ℕ → Quad
  bound : ∀ n, t n ∈ Icc 0 ((r+1)/2)
  step : ∀ n, t (n+1) = 3 * t n - (c n).val r
  domain : ∀ n, (c n).lo r - eps ≤ t n ∧ t n ≤ (c n).hi r + eps

def Tape.flip {r : ℝ} (d : Tape r) : Tape r where
  t n := (r+1)/2 - d.t n
  c n := (d.c n).flip
  bound n := ⟨by linarith [(d.bound n).2], by linarith [(d.bound n).1]⟩
  step n := by
    have h := d.step n
    cases hq : d.c n <;> simp [hq, Quad.val, Quad.flip] at h ⊢ <;> linarith
  domain n := by
    have h := d.domain n
    cases hq : d.c n <;> simp [hq, Quad.lo, Quad.hi, Quad.flip] at h ⊢ <;>
      exact ⟨by linarith [h.2], by linarith [h.1]⟩

def Middle (d : Quad) : Prop := d = lh ∨ d = hl

lemma Tape.low_middle {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) (hru : r ≤ (6337:ℝ)/5094) {n : ℕ}
    (hn : d.c n = lh) : d.c (n+1) = ll ∧ Middle (d.c (n+2)) := by
  have h0 := d.domain n
  have h1 := d.domain (n+1)
  have h2 := d.domain (n+2)
  have s0 := d.step n
  have s1 := d.step (n+1)
  simp only [hn, Quad.lo, Quad.hi, Quad.val, eps] at h0 s0
  have hc : d.c (n+1) = ll := by
    cases hc : d.c (n+1) <;> simp only [hc, Quad.lo, Quad.hi, eps] at h1 <;>
      first | rfl | linarith [h0.2, h1.1]
  refine ⟨hc, ?_⟩
  simp only [hc, Quad.val, sub_zero] at s1
  cases hc2 : d.c (n+2) <;> simp only [hc2, Quad.lo, Quad.hi, eps] at h2 <;>
    first | exact Or.inl rfl | exact Or.inr rfl | linarith [h0.1, h0.2, h2.1, h2.2]

lemma Tape.high_middle {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) (hru : r ≤ (6337:ℝ)/5094) {n : ℕ}
    (hn : d.c n = hl) : d.c (n+1) = hh ∧ Middle (d.c (n+2)) := by
  have h := d.flip.low_middle hrl hru (n := n) (by simp [Tape.flip, Quad.flip, hn])
  constructor
  · have h' := h.1
    cases hc : d.c (n+1) <;> simp [Tape.flip, Quad.flip, hc] at h' ⊢
  · have h' := h.2
    cases hc : d.c (n+2) <;> simp [Tape.flip, Quad.flip, Middle, hc] at h' ⊢

lemma Tape.ban_blocks_low {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) (hru : r ≤ (6337:ℝ)/5094) {n : ℕ}
    (h0 : d.c n = lh) (h2 : d.c (n+2) = hl) (h4 : d.c (n+4) = hl) : False := by
  have h1 := (d.low_middle hrl hru h0).1
  have h3 := (d.high_middle hrl hru h2).1
  have h5 := (d.high_middle hrl hru h4).1
  have s0 := d.step n
  have s1 := d.step (n+1)
  have s2 := d.step (n+2)
  have s3 := d.step (n+3)
  have s4 := d.step (n+4)
  have s5 := d.step (n+5)
  have ht := (d.domain n).2
  simp only [h0, h1, h2, h3, h4, h5, Quad.val, Quad.hi, eps] at s0 s1 s2 s3 s4 s5 ht
  linarith [(d.bound (n+6)).1]

lemma Tape.ban_blocks_high {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) (hru : r ≤ (6337:ℝ)/5094) {n : ℕ}
    (h0 : d.c n = hl) (h2 : d.c (n+2) = lh) (h4 : d.c (n+4) = lh) : False :=
  d.flip.ban_blocks_low hrl hru (n := n)
    (by simp [Tape.flip, Quad.flip, h0])
    (by simp [Tape.flip, Quad.flip, h2])
    (by simp [Tape.flip, Quad.flip, h4])

lemma Tape.ban_extremes_low {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) {n : ℕ}
    (h0 : d.c n = ll) (h1 : d.c (n+1) = hh) (h2 : d.c (n+2) = hh) : False := by
  have s0 := d.step n
  have s1 := d.step (n+1)
  have ht0 := (d.domain n).2
  have ht2 := (d.domain (n+2)).1
  simp only [h0, h1, h2, Quad.val, Quad.lo, Quad.hi, eps] at s0 s1 ht0 ht2
  linarith

lemma Tape.ban_extremes_high {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) {n : ℕ}
    (h0 : d.c n = hh) (h1 : d.c (n+1) = ll) (h2 : d.c (n+2) = ll) : False :=
  d.flip.ban_extremes_low hrl (n := n)
    (by simp [Tape.flip, Quad.flip, h0])
    (by simp [Tape.flip, Quad.flip, h1])
    (by simp [Tape.flip, Quad.flip, h2])

lemma bool_period (f : ℕ → Bool)
    (h : ∀ n, f n ≠ f (n+1) → f (n+2) = f n) :
    ∃ N, ∀ n ≥ N, f (n+2) = f n := by
  by_cases hf : ∃ n, f n ≠ f (n+1)
  · obtain ⟨N, hN⟩ := hf
    refine ⟨N, fun n hn => h n ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => exact hN
    | succ k ih =>
      change f (N+k+1) ≠ f (N+k+2)
      rw [h (N+k) ih]
      exact Ne.symm ih
  · push Not at hf
    exact ⟨0, fun n _ => (hf (n+1)).symm.trans (hf n).symm⟩

lemma Tape.period {r : ℝ} (d : Tape r)
    (hrl : (704:ℝ)/567 ≤ r) (hru : r ≤ (6337:ℝ)/5094) :
    ∃ N, ∀ n ≥ N, d.c (n+4) = d.c n := by
  classical
  by_cases H : ∃ n, Middle (d.c n)
  · obtain ⟨n, hn⟩ := H
    have hm (j : ℕ) : Middle (d.c (n+2*j)) := by
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [show n + 2 * (j+1) = (n+2*j)+2 by omega]
        rcases ih with h | h
        · exact (d.low_middle hrl hru h).2
        · exact (d.high_middle hrl hru h).2
    let f (j : ℕ) : Bool := decide (d.c (n+2*j) = hl)
    have hf (j : ℕ) :
        (f j = false ∧ d.c (n+2*j) = lh ∧ d.c (n+2*j+1) = ll) ∨
        (f j = true ∧ d.c (n+2*j) = hl ∧ d.c (n+2*j+1) = hh) := by
      rcases hm j with h | h
      · exact Or.inl ⟨by simp [f, h], h, (d.low_middle hrl hru h).1⟩
      · exact Or.inr ⟨by simp [f, h], h, (d.high_middle hrl hru h).1⟩
    obtain ⟨K, hK⟩ := bool_period f (by
      intro j hj
      rcases hf j with ⟨e0,h0,_⟩ | ⟨e0,h0,_⟩ <;>
        rcases hf (j+1) with ⟨e1,h1,_⟩ | ⟨e1,h1,_⟩ <;>
        rcases hf (j+2) with ⟨e2,h2,_⟩ | ⟨e2,h2,_⟩ <;>
        rw [e0,e1] at hj <;> first | exact (hj rfl).elim | exact e2.trans e0.symm | skip
      · exact (d.ban_blocks_low hrl hru h0
          (by rwa [show n+2*j+2 = n+2*(j+1) by omega])
          (by rwa [show n+2*j+4 = n+2*(j+2) by omega])).elim
      · exact (d.ban_blocks_high hrl hru h0
          (by rwa [show n+2*j+2 = n+2*(j+1) by omega])
          (by rwa [show n+2*j+4 = n+2*(j+2) by omega])).elim)
    refine ⟨n+2*K, fun m hm' => ?_⟩
    let j := (m-n)/2
    have hj : K ≤ j := by dsimp [j]; omega
    have he := hK j hj
    have hp : d.c (n+2*(j+2)) = d.c (n+2*j) ∧
        d.c (n+2*(j+2)+1) = d.c (n+2*j+1) := by
      rcases hf j with ⟨e0,h0,h1⟩ | ⟨e0,h0,h1⟩ <;>
        rcases hf (j+2) with ⟨e2,h2,h3⟩ | ⟨e2,h2,h3⟩ <;>
        rw [e0,e2] at he <;> first | exact ⟨h2.trans h0.symm, h3.trans h1.symm⟩ | contradiction
    have hcases : m = n+2*j ∨ m = n+2*j+1 := by dsimp [j]; omega
    rcases hcases with heq | heq
    · convert hp.1 using 2; omega
    · convert hp.2 using 2; omega
  · have hex (n : ℕ) : d.c n = ll ∨ d.c n = hh := by
      cases hc : d.c n with
      | ll => exact Or.inl rfl
      | lh => exact (H ⟨n, Or.inl hc⟩).elim
      | hl => exact (H ⟨n, Or.inr hc⟩).elim
      | hh => exact Or.inr rfl
    let f (j : ℕ) : Bool := decide (d.c j = hh)
    have hf (j : ℕ) : (f j = false ∧ d.c j = ll) ∨ (f j = true ∧ d.c j = hh) := by
      rcases hex j with h | h
      · exact Or.inl ⟨by simp [f, h], h⟩
      · exact Or.inr ⟨by simp [f, h], h⟩
    obtain ⟨K,hK⟩ := bool_period f (by
      intro j hj
      rcases hf j with ⟨e0,h0⟩ | ⟨e0,h0⟩ <;>
        rcases hf (j+1) with ⟨e1,h1⟩ | ⟨e1,h1⟩ <;>
        rcases hf (j+2) with ⟨e2,h2⟩ | ⟨e2,h2⟩ <;>
        rw [e0,e1] at hj <;> first | exact (hj rfl).elim | exact e2.trans e0.symm | skip
      · exact (d.ban_extremes_low hrl h0 h1 h2).elim
      · exact (d.ban_extremes_high hrl h0 h1 h2).elim)
    refine ⟨K, fun j hj => ?_⟩
    have he := (hK (j+2) (by omega)).trans (hK j hj)
    rcases hf j with ⟨e0,h0⟩ | ⟨e0,h0⟩ <;>
      rcases hf (j+4) with ⟨e4,h4⟩ | ⟨e4,h4⟩ <;>
      rw [e0,e4] at he <;> first | exact h4.trans h0.symm | contradiction


def joinDigit (d : ℕ) (s : ℝ) : ℝ := (d+s)/3

lemma join_pre {d n : ℕ} (hd : d = 0 ∨ d = 2) {s : ℝ} (hs : s ∈ preCantorSet n) :
    joinDigit d s ∈ preCantorSet (n+1) := by
  rcases hd with rfl | rfl
  · exact Or.inl ⟨s, hs, by simp [joinDigit]⟩
  · exact Or.inr ⟨s, hs, by simp [joinDigit]⟩

lemma join_mem {d : ℕ} (hd : d = 0 ∨ d = 2) {s : ℝ} (hs : s ∈ cantorSet) :
    joinDigit d s ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  rcases hd with rfl | rfl
  · exact Or.inl ⟨s, hs, by simp [joinDigit]⟩
  · exact Or.inr ⟨s, hs, by simp [joinDigit]⟩

lemma one_in_cantor : (1:ℝ) ∈ cantorSet := by
  rw [cantorSet, mem_iInter]
  intro n
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

lemma join_separate {d e : ℕ} (hd : d = 0 ∨ d = 2) (he : e = 0 ∨ e = 2)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (h : joinDigit d u = joinDigit e v) : d = e := by
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
    first | rfl | (exfalso; norm_num [joinDigit] at h; linarith [hu.1,hu.2,hv.1,hv.2])

def ternPrefix (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * ternPrefix d n + d n

def scale (n : ℕ) : ℝ := (1/3:ℝ)^n

def embed (d : ℕ → ℕ) (n : ℕ) (z : ℝ) : ℝ := scale n * ((ternPrefix d n : ℝ) + z)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma embed_step (d : ℕ → ℕ) (n : ℕ) (z : ℝ) :
    embed d (n+1) z = embed d n (joinDigit (d n) z) := by
  simp only [embed, scale, pow_succ, ternPrefix, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    joinDigit]
  ring

lemma embed_mem {d : ℕ → ℕ} (hd : ∀ n, d n = 0 ∨ d n = 2) (n : ℕ)
    {z : ℝ} (hz : z ∈ cantorSet) : embed d n z ∈ cantorSet := by
  induction n generalizing z with
  | zero => simpa [embed, ternPrefix, scale] using hz
  | succ n ih => rw [embed_step]; exact ih (join_mem (hd n) hz)

lemma embed_eq {d : ℕ → ℕ} {u : ℕ → ℝ}
    (hu : ∀ n, u n = joinDigit (d n) (u (n+1))) (n : ℕ) : embed d n (u n) = u 0 := by
  induction n with
  | zero => simp [embed, scale, ternPrefix]
  | succ n ih => rw [embed_step, ← hu n, ih]

def tail (a : ℝ) (n : ℕ) : ℝ := (cantorSequence a).get n

def bit (a : ℝ) (n : ℕ) : Bool := (cantorToBinary a).get n

def digit (a : ℝ) (n : ℕ) : ℕ := cond (bit a n) 2 0

lemma digit_ok (a : ℝ) (n : ℕ) : digit a n = 0 ∨ digit a n = 2 := by
  cases h : bit a n <;> simp [digit, h]

lemma tail_zero (a : ℝ) : tail a 0 = a := by simp [tail, cantorSequence]

lemma tail_mem {a : ℝ} (ha : a ∈ cantorSet) (n : ℕ) : tail a n ∈ cantorSet :=
  cantorSequence_mem_cantorSet ha n

lemma tail_step (a : ℝ) (n : ℕ) : tail a n = joinDigit (digit a n) (tail a (n+1)) := by
  have hd : ((cantorToTernary a).get n : ℕ) = digit a n := by
    simp only [cantorToTernary, Stream'.get_map, digit, bit]
    cases (cantorToBinary a).get n <;> rfl
  have hm : (3:ℝ)^n * Real.ofDigitsTerm (cantorToTernary a).get n = (digit a n:ℝ)/3 := by
    simp only [Real.ofDigitsTerm, hd, Nat.cast_ofNat, pow_succ]
    field_simp
  have hs := cantorSequence_get_succ a n
  rw [hm] at hs
  change tail a (n+1) = 3 * (tail a n - (digit a n:ℝ)/3) at hs
  unfold joinDigit
  linarith

-- Rescale the circle in the two cylinders with ternary words 0202222 and 22200200.
def F (a b : ℝ) : ℝ := (6336+a)^2 + 9*(566+b)^2

def H : ℝ := 3^16

-- The four corner-value intervals cover the entire parent interval.
lemma cover_child {p q h t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 < h)
    (hp' : p+h ≤ 1) (hq' : q+h ≤ 1) (hlo : F p q ≤ t)
    (hhi : t ≤ F (p+h) (q+h)) :
    ∃ d e : ℕ, (d = 0 ∨ d = 2) ∧ (e = 0 ∨ e = 2) ∧
      F (p+h*(d:ℝ)/3) (q+h*(e:ℝ)/3) ≤ t ∧
      t ≤ F (p+h*(d:ℝ)/3+h/3) (q+h*(e:ℝ)/3+h/3) := by
  have o01 : F p (q+2*h/3) ≤ F (p+h/3) (q+h/3) := by
    apply sub_nonneg.mp
    calc
      _ = (h/3)*(2*(6336+p)+h/3-9*(2*(566+q)+h)) := by unfold F; ring
      _ ≥ 0 := mul_nonneg (by positivity) (by linarith)
  have o12 : F (p+2*h/3) q ≤ F (p+h/3) (q+h) := by
    apply sub_nonneg.mp
    calc
      _ = (h/3)*(-2*(6336+p)-h+27*(2*(566+q)+h)) := by unfold F; ring
      _ ≥ 0 := mul_nonneg (by positivity) (by linarith)
  have o23 : F (p+2*h/3) (q+2*h/3) ≤ F (p+h) (q+h/3) := by
    apply sub_nonneg.mp
    calc
      _ = (h/3)*(2*(6336+p)+5*h/3-9*(2*(566+q)+h)) := by unfold F; ring
      _ ≥ 0 := mul_nonneg (by positivity) (by linarith)
  by_cases h0 : t ≤ F (p+h/3) (q+h/3)
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simpa using hlo, by simpa using h0⟩
  by_cases h1 : t ≤ F (p+h/3) (q+h)
  · refine ⟨0, 2, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
    · have he : q+h*(2:ℝ)/3 = q+2*h/3 := by ring
      simpa [he] using o01.trans (le_of_not_ge h0)
    · have he : q+h*(2:ℝ)/3+h/3 = q+h := by ring
      simpa [he] using h1
  by_cases h2 : t ≤ F (p+h) (q+h/3)
  · refine ⟨2, 0, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
    · have he : p+h*(2:ℝ)/3 = p+2*h/3 := by ring
      simpa [he] using o12.trans (le_of_not_ge h1)
    · have he : p+h*(2:ℝ)/3+h/3 = p+h := by ring
      simpa [he] using h2
  · refine ⟨2, 2, Or.inr rfl, Or.inr rfl, ?_, ?_⟩
    · have he (x : ℝ) : x+h*(2:ℝ)/3 = x+2*h/3 := by ring
      simpa [he] using o23.trans (le_of_not_ge h2)
    · have he (x : ℝ) : x+h*(2:ℝ)/3+h/3 = x+h := by ring
      simpa [he] using hhi

lemma child_bounds {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hu : p+h ≤ 1)
    {d : ℕ} (hd : d = 0 ∨ d = 2) :
    0 ≤ p+h*(d:ℝ)/3 ∧ p+h*(d:ℝ)/3+h/3 ≤ 1 := by
  rcases hd with rfl | rfl <;> norm_num <;> constructor <;> linarith

lemma exists_pre (n : ℕ) {p q h t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 < h)
    (hp' : p+h ≤ 1) (hq' : q+h ≤ 1) (hlo : F p q ≤ t)
    (hhi : t ≤ F (p+h) (q+h)) :
    ∃ a ∈ preCantorSet n, ∃ b ∈ preCantorSet n, F (p+h*a) (q+h*b) = t := by
  induction n generalizing p q h with
  | zero =>
    let g (s : ℝ) := F (p+h*s) (q+h*s)
    have hg : Continuous g := by unfold g F; fun_prop
    have ht : t ∈ Icc (g 0) (g 1) := ⟨by simpa [g] using hlo, by simpa [g] using hhi⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      hg.continuousOn ht
    exact ⟨s, hs, s, hs, hst⟩
  | succ n ih =>
    obtain ⟨d, e, hd, he, h0, h1⟩ := cover_child hp hq hh hp' hq' hlo hhi
    have hp2 := child_bounds hp hh.le hp' hd
    have hq2 := child_bounds hq hh.le hq' he
    obtain ⟨a, ha, b, hb, hab⟩ := ih hp2.1 hq2.1 (show 0 < h/3 by positivity)
      hp2.2 hq2.2 h0 h1
    refine ⟨joinDigit d a, join_pre hd ha, joinDigit e b, join_pre he hb, ?_⟩
    have hh' (x s : ℝ) (c : ℕ) : x+h*joinDigit c s = x+h*(c:ℝ)/3+h/3*s := by
      unfold joinDigit; ring
    simpa only [hh'] using hab

lemma exists_cantor (p q h t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 < h)
    (hp' : p+h ≤ 1) (hq' : q+h ≤ 1) (hlo : F p q ≤ t)
    (hhi : t ≤ F (p+h) (q+h)) :
    ∃ a ∈ cantorSet, ∃ b ∈ cantorSet, F (p+h*a) (q+h*b) = t := by
  let g (z : ℝ × ℝ) := F (p+h*z.1) (q+h*z.2)
  let D (n : ℕ) := (preCantorSet n ×ˢ preCantorSet n) ∩ g ⁻¹' {t}
  have hg : Continuous g := by unfold g F; fun_prop
  have hc (n : ℕ) : IsClosed (D n) :=
    ((isClosed_preCantorSet n).prod (isClosed_preCantorSet n)).inter
      (isClosed_singleton.preimage hg)
  have hd (n : ℕ) : D (n+1) ⊆ D n := by
    rintro z ⟨⟨hz₁, hz₂⟩, hgz⟩
    exact ⟨⟨preCantorSet_antitone (Nat.le_succ n) hz₁, preCantorSet_antitone (Nat.le_succ n) hz₂⟩, hgz⟩
  have hn (n : ℕ) : (D n).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := exists_pre n hp hq hh hp' hq' hlo hhi
    exact ⟨(a,b), ⟨ha,hb⟩, hab⟩
  have hcomp : IsCompact (D 0) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hc 0) inter_subset_left
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hd hn hcomp hc
  rw [mem_iInter] at hz
  refine ⟨z.1, ?_, z.2, ?_, (hz 0).2⟩ <;> rw [cantorSet, mem_iInter]
  · exact fun n => (hz n).1.1
  · exact fun n => (hz n).1.2

lemma root_x_mem {b : ℝ} (hb : b ∈ cantorSet) : (566+b)/3^7 ∈ cantorSet := by
  have h := join_mem (.inl (rfl : (0:ℕ)=0)) <| join_mem (.inr (rfl : (2:ℕ)=2)) <|
    join_mem (.inl (rfl : (0:ℕ)=0)) <| join_mem (.inr (rfl : (2:ℕ)=2)) <|
    join_mem (.inr (rfl : (2:ℕ)=2)) <| join_mem (.inr (rfl : (2:ℕ)=2)) <|
    join_mem (.inr (rfl : (2:ℕ)=2)) hb
  convert h using 1
  simp only [joinDigit, Nat.cast_zero, Nat.cast_ofNat]
  ring

lemma root_y_mem {a : ℝ} (ha : a ∈ cantorSet) : (6336+a)/3^8 ∈ cantorSet := by
  have h := join_mem (.inr (rfl : (2:ℕ)=2)) <| join_mem (.inr (rfl : (2:ℕ)=2)) <|
    join_mem (.inr (rfl : (2:ℕ)=2)) <| join_mem (.inl (rfl : (0:ℕ)=0)) <|
    join_mem (.inl (rfl : (0:ℕ)=0)) <| join_mem (.inr (rfl : (2:ℕ)=2)) <|
    join_mem (.inl (rfl : (0:ℕ)=0)) <| join_mem (.inl (rfl : (0:ℕ)=0)) ha
  convert h using 1
  simp only [joinDigit, Nat.cast_zero, Nat.cast_ofNat]
  ring

lemma root_circle {a b : ℝ} (h : F a b = H) :
    ((566+b)/3^7)^2 + ((6336+a)/3^8)^2 = 1 := by
  norm_num [F, H] at h ⊢
  linarith

-- A four-place periodic tail has denominator dividing 3^4 - 1.
def blockNumber (d : ℕ → ℕ) (n : ℕ) : ℕ := 27*d n + 9*d (n+1) + 3*d (n+2) + d (n+3)

lemma block_value {d : ℕ → ℕ} {u : ℕ → ℝ}
    (hs : ∀ n, u n = joinDigit (d n) (u (n+1))) (n : ℕ) :
    81*u n = (blockNumber d n : ℝ) + u (n+4) := by
  have h0 := hs n
  have h1 := hs (n+1)
  have h2 := hs (n+2)
  have h3 := hs (n+3)
  simp only [joinDigit] at h0 h1 h2 h3
  simp only [blockNumber, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

lemma tail_period_value {d : ℕ → ℕ} {u : ℕ → ℝ}
    (hs : ∀ n, u n = joinDigit (d n) (u (n+1)))
    (hu : ∀ n, u n ∈ Icc (0:ℝ) 1) {N : ℕ}
    (hp : ∀ n ≥ N, d (n+4) = d n) : u N = (blockNumber d N : ℝ)/80 := by
  have hb (n : ℕ) (hn : N ≤ n) : blockNumber d (n+4) = blockNumber d n := by
    unfold blockNumber
    rw [hp n hn,
      show n+4+1 = n+1+4 by omega, hp (n+1) (by omega),
      show n+4+2 = n+2+4 by omega, hp (n+2) (by omega),
      show n+4+3 = n+3+4 by omega, hp (n+3) (by omega)]
  have hr (j : ℕ) : blockNumber d (N+4*j) = blockNumber d N := by
    induction j with
    | zero => simp
    | succ j ih => rw [show N+4*(j+1) = (N+4*j)+4 by omega, hb _ (by omega), ih]
  let A : ℝ := (blockNumber d N : ℝ)/80
  have ht (j : ℕ) : u (N+4*j) - A = (81:ℝ)^j * (u N - A) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := block_value hs (N+4*j)
      rw [hr j] at ht
      rw [show N+4*(j+1) = (N+4*j)+4 by omega, pow_succ]
      dsimp [A] at ih ⊢
      linear_combination 81*ih - ht
  have ha (j : ℕ) : (j:ℝ) ≤ (81:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have he : (1:ℝ) ≤ 81^j := one_le_pow₀ (by norm_num)
      linarith
  by_contra hne
  have he : 0 < |u N - A| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨j, hj⟩ := exists_nat_gt ((1+|A|)/|u N - A|)
  have hj' := (div_lt_iff₀ he).mp hj
  have hmul := mul_le_mul_of_nonneg_right (ha j) he.le
  have hv := congrArg abs (ht j)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (81:ℝ)^j)] at hv
  have hs' : |u (N+4*j) - A| ≤ 1+|A| := by
    calc
      _ ≤ |u (N+4*j)| + |A| := by simpa using abs_sub_le (u (N+4*j)) 0 A
      _ ≤ _ := by rw [abs_of_nonneg (hu _).1]; linarith [(hu (N+4*j)).2]
  linarith

-- The elementary obstruction modulo three removes every factor of three in the denominator.
lemma strip_three (n a b : ℕ) (h : a^2+b^2 = (80*3^n)^2) :
    ∃ p q : ℕ, a = p*3^n ∧ b = q*3^n := by
  induction n generalizing a b with
  | zero => exact ⟨a, b, by simp, by simp⟩
  | succ n ih =>
    have hz := congrArg (fun a : ℕ => (a : ZMod 3)) h
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hz
    have hm : (a : ZMod 3)^2 + (b : ZMod 3)^2 = 0 := by
      have ht : (3 : ZMod 3) = 0 := by decide
      have hp : (3 : ZMod 3)^(n+1) = 0 := by rw [ht, zero_pow (Nat.succ_ne_zero n)]
      simpa only [hp, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using hz
    have hd : ∀ x y : ZMod 3, x^2+y^2 = 0 → x = 0 ∧ y = 0 := by decide
    obtain ⟨A, hA⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hd _ _ hm).1
    obtain ⟨B, hB⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hd _ _ hm).2
    have heq : 9*(A^2+B^2) = 9*(80*3^n)^2 := by
      rw [hA, hB, pow_succ] at h
      calc
        _ = (3*A)^2+(3*B)^2 := by ring
        _ = (80*(3^n*3))^2 := h
        _ = _ := by ring
    have he' : A^2+B^2 = (80*3^n)^2 := by omega
    obtain ⟨p,q,hp,hq⟩ := ih A B he'
    exact ⟨p,q,by rw [hA,hp,pow_succ]; ring, by rw [hB,hq,pow_succ]; ring⟩

lemma scaled_tail {a : ℝ} {N A : ℕ} (ha : tail a N = (A:ℝ)/80) :
    (3:ℝ)^N*a = (ternPrefix (digit a) N : ℝ)+(A:ℝ)/80 := by
  have ht := embed_eq (tail_step a) N
  rw [tail_zero, ha, embed] at ht
  calc
    _ = 3^N * (scale N * ((ternPrefix (digit a) N : ℝ)+(A:ℝ)/80)) :=
      congrArg (fun x : ℝ => 3^N*x) ht.symm
    _ = _ := by rw [← mul_assoc]; simp [scale, ne_of_gt (show 0 < (3:ℝ)^N by positivity)]

lemma no_periodic_circle {a b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (h : F a b = H) {N : ℕ}
    (haN : ∀ n ≥ N, digit a (n+4) = digit a n)
    (hbN : ∀ n ≥ N, digit b (n+4) = digit b n)
    (haC : a ∈ cantorSet) (hbC : b ∈ cantorSet) : False := by
  let A := blockNumber (digit a) N
  let B := blockNumber (digit b) N
  let X : ℕ := 3*(80*(566*3^N + ternPrefix (digit b) N) + B)
  let Y : ℕ := 80*(6336*3^N + ternPrefix (digit a) N) + A
  let x : ℝ := (566+b)/3^7
  let y : ℝ := (6336+a)/3^8
  have ha : tail a N = (A:ℝ)/80 :=
    tail_period_value (tail_step a) (fun n => cantorSet_subset_unitInterval (tail_mem haC n)) haN
  have hb' : tail b N = (B:ℝ)/80 :=
    tail_period_value (tail_step b) (fun n => cantorSet_subset_unitInterval (tail_mem hbC n)) hbN
  have hbc := scaled_tail hb'
  have hac := scaled_tail ha
  have hx : (80*3^(N+8):ℝ)*x = (X:ℝ) := by
    dsimp [x,X]
    push_cast
    rw [pow_add]
    norm_num
    linear_combination 240*hbc
  have hy : (80*3^(N+8):ℝ)*y = (Y:ℝ) := by
    dsimp [y,Y]
    push_cast
    rw [pow_add]
    norm_num
    linear_combination 80*hac
  have hs : x^2+y^2 = 1 := root_circle h
  have hnum : (X:ℝ)^2 + (Y:ℝ)^2 = (80*3^(N+8):ℝ)^2 := by
    rw [← hx, ← hy]
    calc
      _ = (80*3^(N+8):ℝ)^2 * (x^2+y^2) := by ring
      _ = _ := by rw [hs, mul_one]
  have hn : X^2+Y^2 = (80*3^(N+8))^2 := by exact_mod_cast hnum
  obtain ⟨p, q, hp, _⟩ := strip_three (N+8) X Y hn
  rw [hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hx
  have hxeq : (3:ℝ)^(N+8)*(80*x) = (3:ℝ)^(N+8)*(p:ℝ) := by linear_combination hx
  have hxeq' := mul_left_cancel₀ (show (3:ℝ)^(N+8) ≠ 0 by positivity) hxeq
  have hb₁ := hb.1
  have hb₂ := hb.2
  have hlo : (20:ℝ) < p := by rw [← hxeq']; dsimp [x]; norm_num at *; linarith
  have hhi : (p:ℝ) < 21 := by rw [← hxeq']; dsimp [x]; norm_num at *; linarith
  have h1 : 20 < p := by exact_mod_cast hlo
  have h2 : p < 21 := by exact_mod_cast hhi
  omega

def Quad.a : Quad → ℕ
  | ll | lh => 0
  | hl | hh => 2

def Quad.b : Quad → ℕ
  | ll | hl => 0
  | lh | hh => 2

lemma Quad.a_ok (c : Quad) : c.a = 0 ∨ c.a = 2 := by cases c <;> simp [Quad.a]
lemma Quad.b_ok (c : Quad) : c.b = 0 ∨ c.b = 2 := by cases c <;> simp [Quad.b]

lemma Quad.eq_of_ab {c d : Quad} (ha : c.a = d.a) (hb : c.b = d.b) : c = d := by
  cases c <;> cases d <;> simp [Quad.a, Quad.b] at ha hb ⊢

def address (a b : ℝ) (n : ℕ) : Quad :=
  match bit a n, bit b n with
  | false, false => ll
  | false, true => lh
  | true, false => hl
  | true, true => hh

lemma address_a (a b : ℝ) (n : ℕ) : (address a b n).a = digit a n := by
  unfold address digit
  cases bit a n <;> cases bit b n <;> rfl

lemma address_b (a b : ℝ) (n : ℕ) : (address a b n).b = digit b n := by
  unfold address digit
  cases bit a n <;> cases bit b n <;> rfl

def lin (r u v : ℝ) : ℝ := (r*u+v)/2

def ratio (a b : ℝ) : ℝ := (6336+a)/(9*(566+b))

lemma ratio_band {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (704:ℝ)/567 ≤ ratio a b ∧ ratio a b ≤ (6337:ℝ)/5094 := by
  have hpos : 0 < 9*(566+b) := by linarith [hb.1]
  unfold ratio
  constructor
  · apply (le_div_iff₀ hpos).2
    linarith [ha.1, hb.2]
  · apply (div_le_iff₀ hpos).2
    linarith [ha.2, hb.1]

lemma lin_bound {r u v : ℝ} (hr : 0 ≤ r) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : lin r u v ∈ Icc (0:ℝ) ((r+1)/2) := by
  unfold lin
  exact ⟨by linarith [mul_nonneg hr hu.1, hv.1],
    by linarith [mul_le_mul_of_nonneg_left hu.2 hr, hv.2]⟩

lemma step_lin (r a b : ℝ) (n : ℕ) :
    lin r (tail a (n+1)) (tail b (n+1)) =
      3*lin r (tail a n) (tail b n) - (address a b n).val r := by
  have ha := tail_step a n
  have hb := tail_step b n
  rw [← address_a a b n] at ha
  rw [← address_b a b n] at hb
  simp only [joinDigit] at ha hb
  have hd (c : Quad) : r*(c.a:ℝ)+(c.b:ℝ) = 2*c.val r := by
    cases c <;> simp only [Quad.a, Quad.b, Quad.val, Nat.cast_zero, Nat.cast_ofNat] <;> ring
  unfold lin
  linear_combination -3*r/2*ha - 3/2*hb - hd (address a b n)/2

lemma exclusive_of_unique {r t : ℝ} {d : Quad}
    (hrl : (704:ℝ)/567 ≤ r)
    (htlo : d.val r/3 ≤ t) (hthi : t ≤ d.val r/3+(r+1)/6)
    (h : ∀ c : Quad, c ≠ d → c.val r/3+eps ≤ t → t ≤ c.val r/3+(r+1)/6-eps → False) :
    d.lo r-eps ≤ t ∧ t ≤ d.hi r+eps := by
  cases d <;> simp only [Quad.val, Quad.lo, Quad.hi, eps] at htlo hthi ⊢
  · refine ⟨by linarith, ?_⟩
    by_contra! hc
    exact h lh (by decide) (by simp only [Quad.val, eps]; linarith)
      (by simp only [Quad.val, eps]; linarith)
  · constructor
    · by_contra! hc
      exact h ll (by decide) (by simp only [Quad.val, eps]; linarith)
        (by simp only [Quad.val, eps]; linarith)
    · by_contra! hc
      exact h hl (by decide) (by simp only [Quad.val, eps]; linarith)
        (by simp only [Quad.val, eps]; linarith)
  · constructor
    · by_contra! hc
      exact h lh (by decide) (by simp only [Quad.val, eps]; linarith)
        (by simp only [Quad.val, eps]; linarith)
    · by_contra! hc
      exact h hh (by decide) (by simp only [Quad.val, eps]; linarith)
        (by simp only [Quad.val, eps]; linarith)
  · refine ⟨?_, by linarith⟩
    by_contra! hc
    exact h hl (by decide) (by simp only [Quad.val, eps]; linarith)
      (by simp only [Quad.val, eps]; linarith)

lemma lin_ll (r : ℝ) (c : Quad) : lin r ((c.a:ℝ)/3) ((c.b:ℝ)/3) = c.val r/3 := by
  cases c <;> simp only [lin, Quad.a, Quad.b, Quad.val, Nat.cast_zero, Nat.cast_ofNat] <;> ring

lemma lin_ur (r : ℝ) (c : Quad) :
    lin r (((c.a:ℝ)+1)/3) (((c.b:ℝ)+1)/3) = c.val r/3+(r+1)/6 := by
  cases c <;> simp only [lin, Quad.a, Quad.b, Quad.val, Nat.cast_zero, Nat.cast_ofNat] <;> ring

lemma dist_le_one {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    |s-u| ≤ 1 := abs_le.2 ⟨by linarith [hs.1,hu.2], by linarith [hs.2,hu.1]⟩

lemma sq_error {s t u v : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : (s-u)^2+9*(t-v)^2 ≤ 10 := by
  have sq_le (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : (a-b)^2 ≤ 1 := by
    obtain ⟨hl,hh⟩ := abs_le.mp (dist_le_one ha hb)
    nlinarith [mul_nonneg (show 0 ≤ 1-(a-b) by linarith) (show 0 ≤ 1+(a-b) by linarith)]
  linarith [sq_le s u hs hu, sq_le t v ht hv]

lemma expansion {a b p q h u v : ℝ} (hb : 0 ≤ b) (ha₁ : p+h*u = a)
    (hb₁ : q+h*v = b) (s t : ℝ) :
    F (p+h*s) (q+h*t) - F a b =
      (36*(566+b)*h)*(lin (ratio a b) s t - lin (ratio a b) u v) +
      h^2*((s-u)^2+9*(t-v)^2) := by
  have he₁ : p+h*s = a+h*(s-u) := by rw [←ha₁]; ring
  have he₂ : q+h*t = b+h*(t-v) := by rw [←hb₁]; ring
  rw [he₁, he₂]
  unfold F lin ratio
  field_simp [show (566+b) ≠ 0 by linarith]
  ring

lemma child_crosses (c : Quad) {a b p q h u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hh : 0 < h) (hsmall : h ≤ 1/81) (hp' : p+h ≤ 1) (hq' : q+h ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha₁ : p+h*u = a) (hb₁ : q+h*v = b) (hf : F a b = H)
    (hl : c.val (ratio a b)/3+eps ≤ lin (ratio a b) u v)
    (hr : lin (ratio a b) u v ≤ c.val (ratio a b)/3+(ratio a b+1)/6-eps) :
    ∃ s ∈ cantorSet, ∃ t ∈ cantorSet,
      F (p+h*joinDigit c.a s) (q+h*joinDigit c.b t) = H := by
  have hb0 : 0 ≤ b := by rw [←hb₁]; exact add_nonneg hq (mul_nonneg hh.le hv.1)
  have hc0 : 0 ≤ 36*(566+b)*h := by positivity
  have ep : 0 ≤ eps := by norm_num [eps]
  have small_corner {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
      (hl' : lin (ratio a b) s t + eps ≤ lin (ratio a b) u v) :
      F (p+h*s) (q+h*t) ≤ H := by
    have hs' := sq_error hs ht hu hv
    have he : h*((s-u)^2+9*(t-v)^2) ≤ 36*(566+b)*eps := by
      calc
        _ ≤ h*10 := mul_le_mul_of_nonneg_left hs' hh.le
        _ ≤ _ := by simp only [eps]; linarith
    have he' := mul_le_mul_of_nonneg_left he hh.le
    have ht' := mul_le_mul_of_nonneg_left (show lin (ratio a b) s t - lin (ratio a b) u v ≤ -eps by linarith) hc0
    have hex := expansion hb0 ha₁ hb₁ s t
    rw [hf] at hex
    linear_combination hex + he' + ht'
  have large_corner {s t : ℝ} (hr' : lin (ratio a b) u v ≤ lin (ratio a b) s t) :
      H ≤ F (p+h*s) (q+h*t) := by
    have hn : 0 ≤ h^2*((s-u)^2+9*(t-v)^2) := by positivity
    have ht' := mul_nonneg hc0 (sub_nonneg.mpr hr')
    rw [← hf, ← sub_nonneg, expansion hb0 ha₁ hb₁]
    exact add_nonneg ht' hn
  have hbot (d : ℕ) (hd : d = 0 ∨ d = 2) : (d:ℝ)/3 ∈ Icc (0:ℝ) 1 := by
    rcases hd with rfl | rfl <;> norm_num
  have htop (x : ℝ) (d : ℕ) : x+h*(((d:ℝ)+1)/3) = x+h*(d:ℝ)/3+h/3 := by ring
  have hleft := small_corner (hbot _ c.a_ok) (hbot _ c.b_ok)
    (by rw [lin_ll]; exact hl)
  have hright := large_corner (s := ((c.a:ℝ)+1)/3) (t := ((c.b:ℝ)+1)/3)
    (by rw [lin_ur]; linarith)
  simp only [htop] at hright
  have hp2 := child_bounds hp hh.le hp' c.a_ok
  have hq2 := child_bounds hq hh.le hq' c.b_ok
  obtain ⟨s, hs, t, ht, hst⟩ := exists_cantor (p+h*(c.a:ℝ)/3) (q+h*(c.b:ℝ)/3) (h/3) H
    hp2.1 hq2.1 (by positivity) hp2.2 hq2.2 (by simpa only [mul_div_assoc] using hleft) hright
  have he (x z : ℝ) (d : ℕ) : x+h*joinDigit d z = x+h*(d:ℝ)/3+h/3*z := by
    unfold joinDigit; ring
  exact ⟨s, hs, t, ht, by simpa only [he] using hst⟩

lemma embed_add (d : ℕ → ℕ) (n : ℕ) (z : ℝ) :
    embed d n z = embed d n 0 + scale n*z := by unfold embed; ring

lemma scaled_dist {p h s t : ℝ} (hh : 0 ≤ h) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |p+h*s-(p+h*t)| ≤ h := by
  rw [show p+h*s-(p+h*t) = h*(s-t) by ring, abs_mul, abs_of_nonneg hh]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (dist_le_one hs ht) hh

def localFibre : Set (ℝ × ℝ) :=
  (cantorSet ×ˢ cantorSet) ∩ (fun z : ℝ × ℝ => F z.1 z.2) ⁻¹' {H}

lemma localFibre_nonempty : localFibre.Nonempty := by
  obtain ⟨a, ha, b, hb, h⟩ := exists_cantor 0 0 1 H (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [F,H]) (by norm_num [F,H])
  refine ⟨(a,b), ⟨ha,hb⟩, ?_⟩
  change F a b = H
  simpa only [zero_add, one_mul] using h

-- An isolated point would give an eventually four-periodic address.
lemma localFibre_perfect : Perfect localFibre := by
  refine ⟨?_, preperfect_iff_nhds.mpr ?_⟩
  · exact (isClosed_cantorSet.prod isClosed_cantorSet).inter
      (isClosed_singleton.preimage (by unfold F; fun_prop))
  rintro ⟨a,b⟩ ⟨⟨ha,hb⟩, hf⟩ U hU
  change F a b = H at hf
  by_contra hnone
  have hisol (z : ℝ × ℝ) (hzu : z ∈ U) (hzs : z ∈ localFibre) : z = (a,b) := by
    by_contra hne
    exact hnone ⟨z, ⟨hzu, hzs⟩, hne⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hlim : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (lt_min hδ (by norm_num : (0:ℝ) < 1/81)))
  let r := ratio a b
  have hbnd := ratio_band (cantorSet_subset_unitInterval ha) (cantorSet_subset_unitInterval hb)
  have hr0 : 0 ≤ r := by exact (by norm_num : (0:ℝ) ≤ 704/567).trans hbnd.1
  have ua (n : ℕ) : tail a n ∈ Icc (0:ℝ) 1 := cantorSet_subset_unitInterval (tail_mem ha n)
  have ub (n : ℕ) : tail b n ∈ Icc (0:ℝ) 1 := cantorSet_subset_unitInterval (tail_mem hb n)
  have hcomp (n : ℕ) (hn : N ≤ n) (c : Quad) (hc : c ≠ address a b n)
      (hlo : c.val r/3+eps ≤ lin r (tail a n) (tail b n))
      (hhi : lin r (tail a n) (tail b n) ≤ c.val r/3+(r+1)/6-eps) : False := by
    let p := embed (digit a) n 0
    let q := embed (digit b) n 0
    let h := scale n
    have hh : 0 < h := scale_pos n
    have hδn : h < δ := (hN n hn).trans_le (min_le_left _ _)
    have h81 : h ≤ 1/81 := (hN n hn).le.trans (min_le_right _ _)
    have hp := (cantorSet_subset_unitInterval (embed_mem (digit_ok a) n zero_mem_cantorSet)).1
    have hq := (cantorSet_subset_unitInterval (embed_mem (digit_ok b) n zero_mem_cantorSet)).1
    have hp' : p+h ≤ 1 := by
      have he := (cantorSet_subset_unitInterval (embed_mem (digit_ok a) n one_in_cantor)).2
      simpa only [embed_add (digit a) n 1, mul_one] using he
    have hq' : q+h ≤ 1 := by
      have he := (cantorSet_subset_unitInterval (embed_mem (digit_ok b) n one_in_cantor)).2
      simpa only [embed_add (digit b) n 1, mul_one] using he
    have hpa : p+h*tail a n = a :=
      (embed_add (digit a) n (tail a n)).symm.trans ((embed_eq (tail_step a) n).trans (tail_zero a))
    have hqb : q+h*tail b n = b :=
      (embed_add (digit b) n (tail b n)).symm.trans ((embed_eq (tail_step b) n).trans (tail_zero b))
    obtain ⟨s, hs, t, ht, hst⟩ := child_crosses c hp hq hh h81 hp' hq' (ua n) (ub n) hpa hqb hf hlo hhi
    let sa := joinDigit c.a s
    let tb := joinDigit c.b t
    have hsa : sa ∈ cantorSet := join_mem c.a_ok hs
    have htb : tb ∈ cantorSet := join_mem c.b_ok ht
    have hpC : p+h*sa ∈ cantorSet := by
      simpa only [embed_add (digit a) n sa] using embed_mem (digit_ok a) n hsa
    have hqC : q+h*tb ∈ cantorSet := by
      simpa only [embed_add (digit b) n tb] using embed_mem (digit_ok b) n htb
    have hz : (p+h*sa,q+h*tb) ∈ localFibre := ⟨⟨hpC,hqC⟩, hst⟩
    have hza : |p+h*sa-a| ≤ h := by
      calc
        _ = |p+h*sa-(p+h*tail a n)| := by rw [hpa]
        _ ≤ h := scaled_dist hh.le (cantorSet_subset_unitInterval hsa) (ua n)
    have hzb : |q+h*tb-b| ≤ h := by
      calc
        _ = |q+h*tb-(q+h*tail b n)| := by rw [hqb]
        _ ≤ h := scaled_dist hh.le (cantorSet_subset_unitInterval htb) (ub n)
    have hdist : (p+h*sa,q+h*tb) ∈ Metric.ball (a,b) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hza.trans_lt hδn, hzb.trans_lt hδn⟩
    have he := hisol _ (hball hdist) hz
    have he₁ : p+h*sa = a := congrArg Prod.fst he
    have he₂ : q+h*tb = b := congrArg Prod.snd he
    have heA : sa = tail a n := mul_left_cancel₀ hh.ne' (by linarith)
    have heB : tb = tail b n := mul_left_cancel₀ hh.ne' (by linarith)
    apply hc
    apply Quad.eq_of_ab
    · rw [address_a]
      apply join_separate c.a_ok (digit_ok a n) (cantorSet_subset_unitInterval hs) (ua (n+1))
      exact heA.trans (tail_step a n)
    · rw [address_b]
      apply join_separate c.b_ok (digit_ok b n) (cantorSet_subset_unitInterval ht) (ub (n+1))
      exact heB.trans (tail_step b n)
  let D : Tape r := {
    t := fun k => lin r (tail a (N+k)) (tail b (N+k))
    c := fun k => address a b (N+k)
    bound := fun k => lin_bound hr0 (ua _) (ub _)
    step := fun k => by simpa only [Nat.add_assoc] using step_lin r a b (N+k)
    domain := fun k => by
      have ht := step_lin r a b (N+k)
      have hn := lin_bound hr0 (ua (N+k+1)) (ub (N+k+1))
      exact exclusive_of_unique hbnd.1 (by linarith [hn.1]) (by linarith [hn.2])
        (hcomp (N+k) (by omega)) }
  obtain ⟨K, hK⟩ := D.period hbnd.1 hbnd.2
  have hp (n : ℕ) (hn : N+K ≤ n) : address a b (n+4) = address a b n := by
    have he := hK (n-N) (by omega)
    change address a b (N+(n-N+4)) = address a b (N+(n-N)) at he
    rwa [show N+(n-N+4) = n+4 by omega, show N+(n-N) = n by omega] at he
  exact no_periodic_circle (cantorSet_subset_unitInterval hb) hf
    (fun n hn => by simpa only [address_a] using congrArg Quad.a (hp n hn))
    (fun n hn => by simpa only [address_b] using congrArg Quad.b (hp n hn)) ha hb

lemma bool_sequences_uncountable : ¬ Countable (ℕ → Bool) := by
  intro hc
  let _ := hc
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hg (fun n => !(g n n))
  have he : g n n = !(g n n) := congrFun hn n
  cases h : g n n <;> simp [h] at he

lemma localFibre_uncountable : ¬ localFibre.Countable := by
  intro hc
  let _ := hc.to_subtype
  obtain ⟨f,hf,_,hfinj⟩ := localFibre_perfect.exists_nat_bool_injection localFibre_nonempty
  let g (s : ℕ → Bool) : localFibre := ⟨f s, hf (mem_range_self s)⟩
  have hg : Function.Injective g := fun _ _ he => hfinj (congrArg Subtype.val he)
  exact bool_sequences_uncountable hg.countable

lemma local_fst_inj : InjOn (fun z : ℝ × ℝ => z.1) localFibre := by
  intro z hz w hw he
  obtain ⟨⟨_, hz₂⟩, hz⟩ := hz
  obtain ⟨⟨_, hw₂⟩, hw⟩ := hw
  change F z.1 z.2 = H at hz
  change F w.1 w.2 = H at hw
  change z.1 = w.1 at he
  rw [he] at hz
  unfold F at hz hw
  have he' : (566+z.2)^2 = (566+w.2)^2 := by linarith
  have hzp : 0 ≤ 566+z.2 := by linarith [(cantorSet_subset_unitInterval hz₂).1]
  have hwp : 0 ≤ 566+w.2 := by linarith [(cantorSet_subset_unitInterval hw₂).1]
  have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp he'
  rw [abs_of_nonneg hzp, abs_of_nonneg hwp] at h
  exact Prod.ext he (by linarith)

lemma local_snd_inj : InjOn (fun z : ℝ × ℝ => z.2) localFibre := by
  intro z hz w hw he
  obtain ⟨⟨hz₁, _⟩, hz⟩ := hz
  obtain ⟨⟨hw₁, _⟩, hw⟩ := hw
  change F z.1 z.2 = H at hz
  change F w.1 w.2 = H at hw
  change z.2 = w.2 at he
  rw [he] at hz
  unfold F at hz hw
  have he' : (6336+z.1)^2 = (6336+w.1)^2 := by linarith
  have hzp : 0 ≤ 6336+z.1 := by linarith [(cantorSet_subset_unitInterval hz₁).1]
  have hwp : 0 ≤ 6336+w.1 := by linarith [(cantorSet_subset_unitInterval hw₁).1]
  have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp he'
  rw [abs_of_nonneg hzp, abs_of_nonneg hwp] at h
  exact Prod.ext (by linarith) he

def rootX (z : ℝ × ℝ) : ℝ := (566+z.2)/3^7

def rootY (z : ℝ × ℝ) : ℝ := (6336+z.1)/3^8

lemma find_transcendental : ∃ z ∈ localFibre, Transcendental ℚ (rootX z) ∧ Transcendental ℚ (rootY z) := by
  classical
  let A : Set ℝ := {x | IsAlgebraic ℚ x}
  have hA : A.Countable := Algebraic.countable ℚ ℝ
  let Bx := localFibre ∩ rootX ⁻¹' A
  let By := localFibre ∩ rootY ⁻¹' A
  have hx : MapsTo rootX Bx A := fun _ hz => hz.2
  have hy : MapsTo rootY By A := fun _ hz => hz.2
  have hBx : Bx.Countable := hx.countable_of_injOn (fun z hz w hw h =>
    local_snd_inj hz.1 hw.1 (by unfold rootX at h; linarith)) hA
  have hBy : By.Countable := hy.countable_of_injOn (fun z hz w hw h =>
    local_fst_inj hz.1 hw.1 (by unfold rootY at h; linarith)) hA
  by_contra h
  apply localFibre_uncountable
  refine (hBx.union hBy).mono ?_
  intro z hz
  by_cases hx' : IsAlgebraic ℚ (rootX z)
  · exact Or.inl ⟨hz,hx'⟩
  · by_cases hy' : IsAlgebraic ℚ (rootY z)
    · exact Or.inr ⟨hz,hy'⟩
    · exact (h ⟨z,hz,hx',hy'⟩).elim

end
end OMA.CantorCircle

theorem OMA.solution : type_of% @OMA.S_mo_506738.main := by
  obtain ⟨⟨a,b⟩, hz, hx, hy⟩ := OMA.CantorCircle.find_transcendental
  obtain ⟨⟨ha,hb⟩, hcircle⟩ := hz
  exact ⟨(566+b)/3^7, (6336+a)/3^8, OMA.CantorCircle.root_x_mem hb,
    OMA.CantorCircle.root_y_mem ha, hx, hy, OMA.CantorCircle.root_circle hcircle⟩
