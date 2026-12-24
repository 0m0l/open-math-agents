import OMAReductions.R_mo_113783_R1

open OMA.S_mo_113783 OMA.R_mo_113783_R1

namespace OMA.P_mo_113783_R1_H1

structure CTData where
  σ : Equiv.Perm ℤ
  r₁ : ℕ
  m₁ : ℕ
  r₂ : ℕ
  m₂ : ℕ
  hr₁ : r₁ < m₁
  hr₂ : r₂ < m₂
  hdisj : ∀ k l : ℤ, (r₁ : ℤ) + k * m₁ ≠ (r₂ : ℤ) + l * m₂
  hforth : ∀ k : ℤ, σ ((r₁ : ℤ) + k * m₁) = (r₂ : ℤ) + k * m₂
  hback : ∀ k : ℤ, σ ((r₂ : ℤ) + k * m₂) = (r₁ : ℤ) + k * m₁
  haway : ∀ x : ℤ, (∀ k : ℤ, x ≠ (r₁ : ℤ) + k * m₁ ∧ x ≠ (r₂ : ℤ) + k * m₂) → σ x = x

lemma CTData.hm₁ (C : CTData) : 0 < C.m₁ := Nat.zero_lt_of_lt C.hr₁
lemma CTData.hm₂ (C : CTData) : 0 < C.m₂ := Nat.zero_lt_of_lt C.hr₂

def CTData.swap (C : CTData) : CTData where
  σ := C.σ
  r₁ := C.r₂
  m₁ := C.m₂
  r₂ := C.r₁
  m₂ := C.m₁
  hr₁ := C.hr₂
  hr₂ := C.hr₁
  hdisj := fun k l h => C.hdisj l k h.symm
  hforth := C.hback
  hback := C.hforth
  haway := fun x hx => C.haway x (fun k => ⟨(hx k).2, (hx k).1⟩)

lemma CTData.invol (C : CTData) : C.σ * C.σ = 1 := by
  ext x
  change C.σ (C.σ x) = x
  by_cases h1 : ∃ k : ℤ, x = (C.r₁ : ℤ) + k * C.m₁
  · obtain ⟨k, rfl⟩ := h1
    rw [C.hforth, C.hback]
  · by_cases h2 : ∃ k : ℤ, x = (C.r₂ : ℤ) + k * C.m₂
    · obtain ⟨k, rfl⟩ := h2
      rw [C.hback, C.hforth]
    · have hx := C.haway x (fun k => ⟨fun h => h1 ⟨k, h⟩, fun h => h2 ⟨k, h⟩⟩)
      rw [hx, hx]

lemma CTData.of_isCT {σ : Equiv.Perm ℤ} (h : IsClassTransposition σ) :
    Nonempty {C : CTData // C.σ = σ} := by
  obtain ⟨r₁, m₁, r₂, m₂, hr₁, hr₂, hdisj, hforth, hback, haway⟩ := h
  exact ⟨⟨⟨σ, r₁, m₁, r₂, m₂, hr₁, hr₂, hdisj, hforth, hback, haway⟩, rfl⟩⟩

inductive Move where
  | a1 | a2 | b1 | b2
  deriving DecidableEq

def Move.inv : Move → Move
  | .a1 => .a2
  | .a2 => .a1
  | .b1 => .b2
  | .b2 => .b1

def Move.isA : Move → Bool
  | .a1 => true
  | .a2 => true
  | .b1 => false
  | .b2 => false

def Move.swapA : Move → Move
  | .a1 => .a2
  | .a2 => .a1
  | .b1 => .b1
  | .b2 => .b2

def Move.swapB : Move → Move
  | .a1 => .a1
  | .a2 => .a2
  | .b1 => .b2
  | .b2 => .b1

def Move.swapAB : Move → Move
  | .a1 => .b1
  | .a2 => .b2
  | .b1 => .a1
  | .b2 => .a2

def Move.rIn (A B : CTData) : Move → ℕ
  | .a1 => A.r₁
  | .a2 => A.r₂
  | .b1 => B.r₁
  | .b2 => B.r₂

def Move.mIn (A B : CTData) : Move → ℕ
  | .a1 => A.m₁
  | .a2 => A.m₂
  | .b1 => B.m₁
  | .b2 => B.m₂

def Move.rOut (A B : CTData) : Move → ℕ
  | .a1 => A.r₂
  | .a2 => A.r₁
  | .b1 => B.r₂
  | .b2 => B.r₁

def Move.mOut (A B : CTData) : Move → ℕ
  | .a1 => A.m₂
  | .a2 => A.m₁
  | .b1 => B.m₂
  | .b2 => B.m₁

def Move.perm (A B : CTData) : Move → Equiv.Perm ℤ
  | .a1 => A.σ
  | .a2 => A.σ
  | .b1 => B.σ
  | .b2 => B.σ

lemma Move.mIn_pos (A B : CTData) (t : Move) : 0 < t.mIn A B := by
  cases t <;> simp [Move.mIn, A.hm₁, A.hm₂, B.hm₁, B.hm₂]

lemma Move.mOut_pos (A B : CTData) (t : Move) : 0 < t.mOut A B := by
  cases t <;> simp [Move.mOut, A.hm₁, A.hm₂, B.hm₁, B.hm₂]

def StepValid (A B : CTData) (t : Move) (x y : ℤ) : Prop :=
  ∃ k : ℤ, x = (t.rIn A B : ℤ) + k * (t.mIn A B : ℤ) ∧
           y = (t.rOut A B : ℤ) + k * (t.mOut A B : ℤ)

lemma StepValid.apply {A B : CTData} {t : Move} {x y : ℤ} (h : StepValid A B t x y) :
    t.perm A B x = y := by
  obtain ⟨k, rfl, rfl⟩ := h
  cases t
  · exact A.hforth k
  · exact A.hback k
  · exact B.hforth k
  · exact B.hback k

lemma StepValid.inv {A B : CTData} {t : Move} {x y : ℤ} (h : StepValid A B t x y) :
    StepValid A B t.inv y x := by
  obtain ⟨k, hx, hy⟩ := h
  cases t <;> exact ⟨k, hy, hx⟩

lemma StepValid.shift {A B : CTData} {t : Move} {x y : ℤ} (h : StepValid A B t x y) (j : ℤ) :
    StepValid A B t (x + j * (t.mIn A B : ℤ)) (y + j * (t.mOut A B : ℤ)) := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact ⟨k + j, by ring, by ring⟩

def Walk (A B : CTData) : List Move → ℤ → ℤ → Prop
  | [], x, y => x = y
  | t :: ts, x, y => ∃ z : ℤ, StepValid A B t x z ∧ Walk A B ts z y

def modStep (A B : CTData) (p : ℕ × ℕ) (t : Move) : ℕ × ℕ :=
  let g := Nat.gcd p.2 (t.mIn A B)
  (p.1 * (t.mIn A B / g), (p.2 / g) * t.mOut A B)

def wordMods (A B : CTData) (w : List Move) : ℕ × ℕ :=
  w.foldl (modStep A B) (1, 1)

lemma modStep_pos (A B : CTData) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (t : Move) :
    0 < (modStep A B (M, N) t).1 ∧ 0 < (modStep A B (M, N) t).2 := by
  dsimp [modStep]
  have hm := t.mIn_pos A B
  have ho := t.mOut_pos A B
  have hg1 : Nat.gcd N (t.mIn A B) ≤ t.mIn A B := Nat.gcd_le_right _ hm
  have hg2 : Nat.gcd N (t.mIn A B) ≤ N := Nat.gcd_le_left _ hN
  have hg0 : 0 < Nat.gcd N (t.mIn A B) := Nat.gcd_pos_of_pos_left _ hN
  exact ⟨Nat.mul_pos hM (Nat.div_pos hg1 hg0), Nat.mul_pos (Nat.div_pos hg2 hg0) ho⟩

lemma foldl_modStep_pos (A B : CTData) (w : List Move) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    0 < (w.foldl (modStep A B) (M, N)).1 ∧ 0 < (w.foldl (modStep A B) (M, N)).2 := by
  induction w generalizing M N with
  | nil => exact ⟨hM, hN⟩
  | cons t ts ih =>
    have h1 := modStep_pos A B hM hN t
    exact ih h1.1 h1.2

lemma wordMods_pos (A B : CTData) (w : List Move) :
    0 < (wordMods A B w).1 ∧ 0 < (wordMods A B w).2 :=
  foldl_modStep_pos A B w Nat.one_pos Nat.one_pos

lemma walk_append {A B : CTData} {w₁ w₂ : List Move} {x y z : ℤ}
    (h1 : Walk A B w₁ x y) (h2 : Walk A B w₂ y z) : Walk A B (w₁ ++ w₂) x z := by
  induction w₁ generalizing x with
  | nil =>
    cases h1
    exact h2
  | cons t ts ih =>
    obtain ⟨u, htu, hts⟩ := h1
    exact ⟨u, htu, ih hts⟩

lemma walk_scaling_aux (A B : CTData) (w : List Move) {M N : ℕ} (hN : 0 < N)
    {x₀ y₀ : ℤ}
    (hstep : ∀ k : ℤ, Walk A B w (x₀ + k * (M : ℤ)) (y₀ + k * (N : ℤ)))
    (t : Move) {z₀ : ℤ} (ht : StepValid A B t y₀ z₀) :
    ∀ k : ℤ, Walk A B (w ++ [t])
      (x₀ + k * ((modStep A B (M, N) t).1 : ℤ))
      (z₀ + k * ((modStep A B (M, N) t).2 : ℤ)) := by
  intro k
  dsimp [modStep]
  set g := Nat.gcd N (t.mIn A B)
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  have hgm : g ∣ t.mIn A B := Nat.gcd_dvd_right _ _
  have hmul : ((t.mIn A B / g : ℕ) : ℤ) * (N : ℤ) = ((N / g : ℕ) : ℤ) * (t.mIn A B : ℤ) := by
    have h1 : (t.mIn A B / g) * g = t.mIn A B := Nat.div_mul_cancel hgm
    have h2 : (N / g) * g = N := Nat.div_mul_cancel hgN
    have h1z : ((t.mIn A B / g : ℕ) : ℤ) * (g : ℤ) = (t.mIn A B : ℤ) := by exact_mod_cast h1
    have h2z : ((N / g : ℕ) : ℤ) * (g : ℤ) = (N : ℤ) := by exact_mod_cast h2
    have hg0 : (g : ℤ) ≠ 0 := by
      have : 0 < g := Nat.gcd_pos_of_pos_left _ hN
      omega
    apply mul_right_cancel₀ hg0
    calc ((t.mIn A B / g : ℕ) : ℤ) * (N : ℤ) * (g : ℤ)
        = ((t.mIn A B / g : ℕ) : ℤ) * (g : ℤ) * (N : ℤ) := by ring
      _ = (t.mIn A B : ℤ) * ((N / g : ℕ) : ℤ) * (g : ℤ) := by rw [h1z, ← h2z]; ring
      _ = ((N / g : ℕ) : ℤ) * (t.mIn A B : ℤ) * (g : ℤ) := by ring
  have hw := hstep (k * ((t.mIn A B / g : ℕ) : ℤ))
  have hL : x₀ + k * ((t.mIn A B / g : ℕ) : ℤ) * (M : ℤ) =
            x₀ + k * ((M * (t.mIn A B / g) : ℕ) : ℤ) := by push_cast; ring
  have hR : y₀ + k * ((t.mIn A B / g : ℕ) : ℤ) * (N : ℤ) =
            y₀ + (k * ((N / g : ℕ) : ℤ)) * (t.mIn A B : ℤ) := by
    calc y₀ + k * ((t.mIn A B / g : ℕ) : ℤ) * (N : ℤ)
        = y₀ + k * (((t.mIn A B / g : ℕ) : ℤ) * (N : ℤ)) := by ring
      _ = y₀ + k * (((N / g : ℕ) : ℤ) * (t.mIn A B : ℤ)) := by rw [hmul]
      _ = y₀ + (k * ((N / g : ℕ) : ℤ)) * (t.mIn A B : ℤ) := by ring
  rw [hL, hR] at hw
  have ht' := ht.shift (k * ((N / g : ℕ) : ℤ))
  have hZ : z₀ + k * ((N / g : ℕ) : ℤ) * (t.mOut A B : ℤ) =
            z₀ + k * (((N / g) * t.mOut A B : ℕ) : ℤ) := by push_cast; ring
  rw [hZ] at ht'
  exact walk_append hw ⟨_, ht', rfl⟩

lemma walk_scaling (A B : CTData) (w : List Move) {x y : ℤ} (h : Walk A B w x y) :
    ∀ k : ℤ, Walk A B w (x + k * ((wordMods A B w).1 : ℤ)) (y + k * ((wordMods A B w).2 : ℤ)) := by
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    cases h
    intro k
    simp [Walk, wordMods]
  | append_singleton w t ih =>
    have hsplit : ∃ z, Walk A B w x z ∧ StepValid A B t z y := by
      clear ih
      induction w generalizing x with
      | nil =>
        obtain ⟨z, hz, rfl⟩ := h
        exact ⟨x, rfl, hz⟩
      | cons s ss ihs =>
        obtain ⟨u, hsu, hrest⟩ := h
        obtain ⟨z, hz, htz⟩ := ihs hrest
        exact ⟨z, ⟨u, hsu, hz⟩, htz⟩
    obtain ⟨z, hw, htz⟩ := hsplit
    have hpos := wordMods_pos A B w
    have hres := walk_scaling_aux A B w hpos.2 (ih hw) t htz
    simpa [wordMods, List.foldl_append] using hres

lemma walk_eval_evenA {A B : CTData} : ∀ (m : ℕ) (w : List Move) (x y : ℤ),
    w.length = 2 * m →
    (∀ i (hi : i < w.length), (w.get ⟨i, hi⟩).isA = (i % 2 == 0)) →
    Walk A B w x y → ((B.σ * A.σ) ^ m) x = y
  | 0, [], x, y, _, _, h => by
    cases h
    simp
  | 0, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | m + 1, t1 :: t2 :: ts, x, y, hlen, halt, hwalk => by
    obtain ⟨z1, h1, z2, h2, hrest⟩ := hwalk
    have ht1 : t1.isA = true := by
      have := halt 0 (by simp)
      simpa using this
    have ht2 : t2.isA = false := by
      have := halt 1 (by simp)
      simpa using this
    have hp1 : t1.perm A B = A.σ := by cases t1 <;> simp [Move.isA, Move.perm] at ht1 ⊢
    have hp2 : t2.perm A B = B.σ := by cases t2 <;> simp [Move.isA, Move.perm] at ht2 ⊢
    have hstep : (B.σ * A.σ) x = z2 := by
      change B.σ (A.σ x) = z2
      rw [← hp1, h1.apply, ← hp2, h2.apply]
    have hlen' : ts.length = 2 * m := by simp at hlen; omega
    have halt' : ∀ i (hi : i < ts.length), (ts.get ⟨i, hi⟩).isA = (i % 2 == 0) := by
      intro i hi
      have := halt (i + 2) (by simp; omega)
      simpa [Nat.add_mod] using this
    have ih := walk_eval_evenA m ts z2 y hlen' halt' hrest
    rw [pow_succ, Equiv.Perm.mul_apply, hstep, ih]
  | m + 1, [], _, _, hlen, _, _ => by simp at hlen
  | m + 1, [_], _, _, hlen, _, _ => by simp at hlen; omega

lemma iterated_affine_step (g : Equiv.Perm ℤ) (G p q : ℕ) (hcop : Nat.Coprime p q)
    (x y : ℤ) (hG : (G : ℤ) ∣ (y - x))
    (hg : ∀ k : ℤ, g (x + k * ((G * p : ℕ) : ℤ)) = y + k * ((G * q : ℕ) : ℤ)) :
    ∀ d : ℕ, 1 ≤ d → ∃ z w : ℤ, (G : ℤ) ∣ (w - x) ∧
      ∀ t : ℤ, (g ^ d) (z + t * ((G * p ^ d : ℕ) : ℤ)) = w + t * ((G * q ^ d : ℕ) : ℤ) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨x, y, hG, ?_⟩
    intro t
    simpa using hg t
  | succ d hd ih =>
    obtain ⟨z, w, hGw, hgd⟩ := ih
    obtain ⟨c, hc⟩ := hGw
    have hcop_d : Nat.Coprime p (q ^ d) := hcop.pow_right d
    have hbez : IsCoprime (p : ℤ) ((q ^ d : ℕ) : ℤ) := by exact_mod_cast hcop_d.isCoprime
    obtain ⟨u, v, huv⟩ := hbez
    -- u * p + v * q^d = 1 -> (-c * v) * q^d + c = c * u * p
    let t₀ : ℤ := -c * v
    let k₀ : ℤ := c * u
    have hlin : c + t₀ * ((q ^ d : ℕ) : ℤ) = k₀ * (p : ℤ) := by
      dsimp [t₀, k₀]
      calc c + -c * v * ((q ^ d : ℕ) : ℤ)
          = c * (1 - v * ((q ^ d : ℕ) : ℤ)) := by ring
        _ = c * (u * (p : ℤ)) := by rw [← huv]; ring
        _ = c * u * (p : ℤ) := by ring
    let z' : ℤ := z + t₀ * ((G * p ^ d : ℕ) : ℤ)
    let w' : ℤ := y + k₀ * ((G * q : ℕ) : ℤ)
    refine ⟨z', w', ?_, ?_⟩
    · obtain ⟨c0, hc0⟩ := hG
      refine ⟨c0 + k₀ * (q : ℤ), ?_⟩
      dsimp [w']
      calc y + k₀ * ((G * q : ℕ) : ℤ) - x
          = (y - x) + k₀ * ((G * q : ℕ) : ℤ) := by ring
        _ = (G : ℤ) * c0 + k₀ * ((G : ℤ) * (q : ℤ)) := by rw [hc0]; push_cast; ring
        _ = (G : ℤ) * (c0 + k₀ * (q : ℤ)) := by ring
    · intro s
      have harg : z' + s * ((G * p ^ (d + 1) : ℕ) : ℤ) =
                  z + (t₀ + s * (p : ℤ)) * ((G * p ^ d : ℕ) : ℤ) := by
        dsimp [z']; push_cast [pow_succ]; ring
      have hmid : w + (t₀ + s * (p : ℤ)) * ((G * q ^ d : ℕ) : ℤ) =
                  x + (k₀ + s * ((q ^ d : ℕ) : ℤ)) * ((G * p : ℕ) : ℤ) := by
        have hw : w = x + (G : ℤ) * c := by linarith
        rw [hw]
        calc x + (G : ℤ) * c + (t₀ + s * (p : ℤ)) * ((G * q ^ d : ℕ) : ℤ)
            = x + (G : ℤ) * (c + t₀ * ((q ^ d : ℕ) : ℤ)) +
              s * (p : ℤ) * ((G : ℤ) * ((q ^ d : ℕ) : ℤ)) := by push_cast; ring
          _ = x + (G : ℤ) * (k₀ * (p : ℤ)) +
              s * (p : ℤ) * ((G : ℤ) * ((q ^ d : ℕ) : ℤ)) := by rw [hlin]
          _ = x + (k₀ + s * ((q ^ d : ℕ) : ℤ)) * ((G * p : ℕ) : ℤ) := by push_cast; ring
      rw [pow_succ', Equiv.Perm.mul_apply, harg, hgd, hmid, hg]
      dsimp [w']
      push_cast [pow_succ]
      ring

lemma iterated_affine_infinite_order (g : Equiv.Perm ℤ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {x y : ℤ} (hxy : x ≠ y) (hdvd : (Nat.gcd M N : ℤ) ∣ (y - x))
    (hg : ∀ k : ℤ, g (x + k * (M : ℤ)) = y + k * (N : ℤ)) :
    ¬ IsOfFinOrder g := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨d, hd, hgd⟩ := hfin
  by_cases hMN : M = N
  · subst hMN
    have hM' : (M : ℤ) ∣ (y - x) := by simpa using hdvd
    obtain ⟨c, hc⟩ := hM'
    have hc0 : c ≠ 0 := by
      intro hc0; apply hxy
      have : y - x = 0 := by rw [hc, hc0, mul_zero]
      omega
    have hpow : ∀ n : ℕ, (g ^ n) x = x + (n : ℤ) * c * (M : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have := hg ((n : ℤ) * c)
        rw [this]
        have hy : y = x + (M : ℤ) * c := by linarith
        rw [hy]
        push_cast
        ring
    have h1 : (g ^ d) x = x := by rw [hgd]; rfl
    rw [hpow d] at h1
    have h2 : (d : ℤ) * c * (M : ℤ) = 0 := by linarith
    have hd0 : (d : ℤ) ≠ 0 := by omega
    have hM0 : (M : ℤ) ≠ 0 := by omega
    rcases mul_eq_zero.mp h2 with h2' | h2'
    · rcases mul_eq_zero.mp h2' with h3 | h3
      · exact hd0 h3
      · exact hc0 h3
    · exact hM0 h2'
  · set G := Nat.gcd M N
    set p := M / G
    set q := N / G
    have hGpos : 0 < G := Nat.gcd_pos_of_pos_left _ hM
    have hGp : G * p = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M N)
    have hGq : G * q = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right M N)
    have hp : 0 < p := Nat.div_pos (Nat.gcd_le_left _ hM) hGpos
    have hq : 0 < q := Nat.div_pos (Nat.gcd_le_right _ hN) hGpos
    have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hGpos
    have hg' : ∀ k : ℤ, g (x + k * ((G * p : ℕ) : ℤ)) = y + k * ((G * q : ℕ) : ℤ) := by
      simpa [hGp, hGq] using hg
    obtain ⟨z, w, _, hstep⟩ := iterated_affine_step g G p q hcop x y hdvd hg' d hd
    have h0 := hstep 0
    have h1 := hstep 1
    rw [hgd] at h0 h1
    simp only [Equiv.Perm.one_apply, zero_mul, add_zero, one_mul] at h0 h1
    have heq : ((G * p ^ d : ℕ) : ℤ) = ((G * q ^ d : ℕ) : ℤ) := by linarith
    have heqN : G * p ^ d = G * q ^ d := by exact_mod_cast heq
    have hpq_pow : p ^ d = q ^ d := Nat.eq_of_mul_eq_mul_left hGpos heqN
    have hpq : p = q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hpq_pow (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
      · exact absurd hpq_pow.symm (ne_of_lt (Nat.pow_lt_pow_left hgt (by omega)))
    apply hMN
    rw [← hGp, ← hGq, hpq]

lemma isOfFinOrder_mul_comm_invol {a b : Equiv.Perm ℤ} (ha : a * a = 1) :
    IsOfFinOrder (a * b) → IsOfFinOrder (b * a) := by
  intro h
  rw [isOfFinOrder_iff_pow_eq_one] at h ⊢
  obtain ⟨d, hd, hpow⟩ := h
  refine ⟨d, hd, ?_⟩
  have hconj : b * a = a * (a * b) * a := by
    calc b * a = 1 * b * a := by rw [one_mul]
      _ = (a * a) * b * a := by rw [ha]
      _ = a * (a * b) * a := by rw [mul_assoc a a b]
  have hpow_conj : ∀ n : ℕ, (a * (a * b) * a) ^ n = a * (a * b) ^ n * a := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc a * (a * b) ^ n * a * (a * (a * b) * a)
          = a * (a * b) ^ n * (a * a) * (a * b) * a := by group
        _ = a * ((a * b) ^ n * (a * b)) * a := by rw [ha]; group
  rw [hconj, hpow_conj d, hpow, mul_one, ha]

lemma walk_evenA_not_finOrder {A B : CTData} {w : List Move} {m : ℕ} {x y : ℤ}
    (hlen : w.length = 2 * m)
    (halt : ∀ i (hi : i < w.length), (w.get ⟨i, hi⟩).isA = (i % 2 == 0))
    (hwalk : Walk A B w x y) (hxy : x ≠ y)
    (hdvd : (Nat.gcd (wordMods A B w).1 (wordMods A B w).2 : ℤ) ∣ (y - x)) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  intro hfin
  have hfinBA : IsOfFinOrder (B.σ * A.σ) := isOfFinOrder_mul_comm_invol A.invol hfin
  have hfinM : IsOfFinOrder ((B.σ * A.σ) ^ m) := hfinBA.pow
  have hpos := wordMods_pos A B w
  have hg : ∀ k : ℤ, ((B.σ * A.σ) ^ m) (x + k * ((wordMods A B w).1 : ℤ)) =
                     y + k * ((wordMods A B w).2 : ℤ) := by
    intro k
    exact walk_eval_evenA m w _ _ hlen halt (walk_scaling A B w hwalk k)
  exact iterated_affine_infinite_order ((B.σ * A.σ) ^ m) hpos.1 hpos.2 hxy hdvd hg hfinM

lemma int_dvd_of_padicVal {G : ℕ} (hG : 0 < G) {z : ℤ} (hz : z ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p G ≤ padicValInt p z) :
    (G : ℤ) ∣ z := by
  apply Int.natCast_dvd.mpr
  rw [← Nat.factorization_le_iff_dvd (by omega) (Int.natAbs_ne_zero.mpr hz)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def G hp, Nat.factorization_def z.natAbs hp]
    exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma padicValNat_gcd {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (Nat.gcd a b) = min (padicValNat p a) (padicValNat p b) := by
  have hp : p.Prime := Fact.out
  have h1 : (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_gcd ha hb]
    rfl
  rwa [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp] at h1

def vpStep (u1 u2 v1 v2 : ℕ) (ef : ℕ × ℕ) (t : Move) : ℕ × ℕ :=
  let ab : ℕ × ℕ := match t with
    | .a1 => (u1, u2)
    | .a2 => (u2, u1)
    | .b1 => (v1, v2)
    | .b2 => (v2, v1)
  let g := min ef.2 ab.1
  (ef.1 + (ab.1 - g), (ef.2 - g) + ab.2)

def vpWord (u1 u2 v1 v2 : ℕ) (w : List Move) : ℕ × ℕ :=
  w.foldl (vpStep u1 u2 v1 v2) (0, 0)

lemma padicValNat_foldl_modStep (A B : CTData) (p : ℕ) [Fact p.Prime] (w : List Move)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    let u1 := padicValNat p A.m₁
    let u2 := padicValNat p A.m₂
    let v1 := padicValNat p B.m₁
    let v2 := padicValNat p B.m₂
    (padicValNat p (w.foldl (modStep A B) (M, N)).1,
     padicValNat p (w.foldl (modStep A B) (M, N)).2) =
    w.foldl (vpStep u1 u2 v1 v2) (padicValNat p M, padicValNat p N) := by
  induction w generalizing M N with
  | nil => rfl
  | cons t ts ih =>
    have hpos := modStep_pos A B hM hN t
    simp only [List.foldl_cons]
    rw [ih hpos.1 hpos.2]
    congr 1
    dsimp [modStep, vpStep]
    have hmIn : t.mIn A B ≠ 0 := Nat.ne_of_gt (t.mIn_pos A B)
    have hmOut : t.mOut A B ≠ 0 := Nat.ne_of_gt (t.mOut_pos A B)
    have hM0 : M ≠ 0 := Nat.ne_of_gt hM
    have hN0 : N ≠ 0 := Nat.ne_of_gt hN
    set g := Nat.gcd N (t.mIn A B)
    have hgN : g ∣ N := Nat.gcd_dvd_left _ _
    have hgm : g ∣ t.mIn A B := Nat.gcd_dvd_right _ _
    have hdiv1 : t.mIn A B / g ≠ 0 := by
      have : 0 < t.mIn A B / g := Nat.div_pos (Nat.gcd_le_right _ (t.mIn_pos A B)) (Nat.gcd_pos_of_pos_left _ hN)
      omega
    have hdiv2 : N / g ≠ 0 := by
      have : 0 < N / g := Nat.div_pos (Nat.gcd_le_left _ hN) (Nat.gcd_pos_of_pos_left _ hN)
      omega
    have hvg : padicValNat p g = min (padicValNat p N) (padicValNat p (t.mIn A B)) :=
      padicValNat_gcd hN0 hmIn
    have hv1 : padicValNat p (M * (t.mIn A B / g)) =
               padicValNat p M + (padicValNat p (t.mIn A B) - padicValNat p g) := by
      rw [padicValNat.mul hM0 hdiv1, padicValNat.div_of_dvd hgm]
    have hv2 : padicValNat p ((N / g) * t.mOut A B) =
               (padicValNat p N - padicValNat p g) + padicValNat p (t.mOut A B) := by
      rw [padicValNat.mul hdiv2 hmOut, padicValNat.div_of_dvd hgN]
    rw [hv1, hv2, hvg]
    cases t <;> rfl

lemma padicValNat_wordMods (A B : CTData) (p : ℕ) [Fact p.Prime] (w : List Move) :
    (padicValNat p (wordMods A B w).1, padicValNat p (wordMods A B w).2) =
    vpWord (padicValNat p A.m₁) (padicValNat p A.m₂)
           (padicValNat p B.m₁) (padicValNat p B.m₂) w := by
  have h := padicValNat_foldl_modStep A B p w Nat.one_pos Nat.one_pos
  simpa [wordMods, vpWord, padicValNat_one_right] using h

lemma padicValNat_wordMods_fst (A B : CTData) (p : ℕ) [Fact p.Prime] (w : List Move) :
    padicValNat p (wordMods A B w).1 =
    (vpWord (padicValNat p A.m₁) (padicValNat p A.m₂)
            (padicValNat p B.m₁) (padicValNat p B.m₂) w).1 := by
  simpa using congrArg Prod.fst (padicValNat_wordMods A B p w)

lemma padicValNat_wordMods_snd (A B : CTData) (p : ℕ) [Fact p.Prime] (w : List Move) :
    padicValNat p (wordMods A B w).2 =
    (vpWord (padicValNat p A.m₁) (padicValNat p A.m₂)
            (padicValNat p B.m₁) (padicValNat p B.m₂) w).2 := by
  simpa using congrArg Prod.snd (padicValNat_wordMods A B p w)

def SimpleWalk (A B : CTData) (w : List Move) (x : Fin (w.length + 1) → ℤ) : Prop :=
  Function.Injective x ∧
  ∀ i : Fin w.length, StepValid A B (w.get i) (x i.castSucc) (x i.succ)

lemma simpleWalk_to_walk {A B : CTData} : ∀ (w : List Move) (x : Fin (w.length + 1) → ℤ),
    SimpleWalk A B w x → Walk A B w (x 0) (x (Fin.last w.length))
  | [], x, _ => rfl
  | t :: ts, x, ⟨hinj, hstep⟩ => by
    refine ⟨x 1, hstep 0, ?_⟩
    let x' : Fin (ts.length + 1) → ℤ := fun i => x i.succ
    have hsw' : SimpleWalk A B ts x' := by
      refine ⟨fun i j hij => Fin.succ_injective _ (hinj hij), ?_⟩
      intro i
      simpa [x'] using hstep i.succ
    exact simpleWalk_to_walk ts x' hsw'

lemma padicValInt_neg_sub {p : ℕ} (a b : ℤ) :
    padicValInt p (a - b) = padicValInt p (b - a) := by
  have h : (a - b).natAbs = (b - a).natAbs := by
    rw [← Int.natAbs_neg]
    congr 1
    ring
  simp only [padicValInt, h]

lemma padicValInt_ultrametric {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (_hab : a ≠ b) (_hbc : b ≠ c) (hac : a ≠ c) :
    min (padicValInt p (a - b)) (padicValInt p (b - c)) ≤ padicValInt p (a - c) := by
  set k := min (padicValInt p (a - b)) (padicValInt p (b - c))
  have hk1 : (p ^ k : ℕ) ∣ (a - b).natAbs :=
    Nat.dvd_trans (Nat.pow_dvd_pow p (min_le_left _ _)) pow_padicValNat_dvd
  have hk2 : (p ^ k : ℕ) ∣ (b - c).natAbs :=
    Nat.dvd_trans (Nat.pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have hk1z : ((p ^ k : ℕ) : ℤ) ∣ (a - b) := Int.natCast_dvd.mpr hk1
  have hk2z : ((p ^ k : ℕ) : ℤ) ∣ (b - c) := Int.natCast_dvd.mpr hk2
  have hk3z : ((p ^ k : ℕ) : ℤ) ∣ (a - c) := by
    have : a - c = (a - b) + (b - c) := by ring
    rw [this]
    exact dvd_add hk1z hk2z
  have hk3 : p ^ k ∣ (a - c).natAbs := Int.natCast_dvd.mp hk3z
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hac))).mp hk3

lemma padicValInt_le_of_dvd {p m : ℕ} [Fact p.Prime] (_hm : 0 < m) {z : ℤ} (hz : z ≠ 0)
    (hdvd : (m : ℤ) ∣ z) :
    padicValNat p m ≤ padicValInt p z := by
  have hdvd' : m ∣ z.natAbs := Int.natCast_dvd.mp hdvd
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz)).mp
    (Nat.dvd_trans pow_padicValNat_dvd hdvd')

lemma padicValInt_aff_eq {p m₁ m₂ : ℕ} [Fact p.Prime] (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {d₁ d₂ : ℤ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (heq : (m₁ : ℤ) * d₂ = (m₂ : ℤ) * d₁) :
    padicValInt p d₂ + padicValNat p m₁ = padicValInt p d₁ + padicValNat p m₂ := by
  have hm1z : (m₁ : ℤ) ≠ 0 := by omega
  have hm2z : (m₂ : ℤ) ≠ 0 := by omega
  have hL : padicValInt p ((m₁ : ℤ) * d₂) = padicValNat p m₁ + padicValInt p d₂ := by
    rw [padicValInt.mul hm1z hd₂, padicValInt.of_nat]
  have hR : padicValInt p ((m₂ : ℤ) * d₁) = padicValNat p m₂ + padicValInt p d₁ := by
    rw [padicValInt.mul hm2z hd₁, padicValInt.of_nat]
  have h := congrArg (padicValInt p) heq
  rw [hL, hR] at h
  omega

lemma stepValid_dvd_in {A B : CTData} {t : Move} {x₁ y₁ x₂ y₂ : ℤ}
    (h1 : StepValid A B t x₁ y₁) (h2 : StepValid A B t x₂ y₂) :
    ((t.mIn A B : ℕ) : ℤ) ∣ (x₁ - x₂) := by
  obtain ⟨k1, rfl, _⟩ := h1
  obtain ⟨k2, rfl, _⟩ := h2
  exact ⟨k1 - k2, by ring⟩

lemma stepValid_dvd_out {A B : CTData} {t : Move} {x₁ y₁ x₂ y₂ : ℤ}
    (h1 : StepValid A B t x₁ y₁) (h2 : StepValid A B t x₂ y₂) :
    ((t.mOut A B : ℕ) : ℤ) ∣ (y₁ - y₂) := by
  obtain ⟨k1, _, rfl⟩ := h1
  obtain ⟨k2, _, rfl⟩ := h2
  exact ⟨k1 - k2, by ring⟩

lemma stepValid_aff_rel {A B : CTData} {t : Move} {x₁ y₁ x₂ y₂ : ℤ}
    (h1 : StepValid A B t x₁ y₁) (h2 : StepValid A B t x₂ y₂) :
    ((t.mIn A B : ℕ) : ℤ) * (y₁ - y₂) = ((t.mOut A B : ℕ) : ℤ) * (x₁ - x₂) := by
  obtain ⟨k1, rfl, rfl⟩ := h1
  obtain ⟨k2, rfl, rfl⟩ := h2
  ring

lemma pattern_sq {A B : CTData} {u : List Move} {m : ℕ} (hm : 0 < m)
    (hlen : u.length = 2 * m)
    (halt : ∀ i (hi : i < u.length), (u.get ⟨i, hi⟩).isA = (i % 2 == 0))
    {x : Fin ((u ++ u).length + 1) → ℤ}
    (hsw : SimpleWalk A B (u ++ u) x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  -- Both x 0 and x u.length follow u!
  let x1 : Fin (u.length + 1) → ℤ := fun i => x ⟨i.val, by simp; omega⟩
  let x2 : Fin (u.length + 1) → ℤ := fun i => x ⟨u.length + i.val, by simp; omega⟩
  have hsw1 : SimpleWalk A B u x1 := by
    refine ⟨fun i j hij => Fin.ext (by have := hsw.1 hij; simpa using congrArg Fin.val this), ?_⟩
    intro i
    have hs := hsw.2 ⟨i.val, by simp; omega⟩
    have hget : (u ++ u).get ⟨i.val, by simp; omega⟩ = u.get i := by
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
    rw [hget] at hs
    exact hs
  have hsw2 : SimpleWalk A B u x2 := by
    refine ⟨fun i j hij => Fin.ext (by have := hsw.1 hij; have := congrArg Fin.val this; simp at this; omega), ?_⟩
    intro i
    have hs := hsw.2 ⟨u.length + i.val, by simp⟩
    have hget : (u ++ u).get ⟨u.length + i.val, by simp⟩ = u.get i := by
      simp [List.get_eq_getElem]
    rw [hget] at hs
    simpa [x2, Nat.add_assoc] using hs
  have hw1 : Walk A B u (x1 0) (x1 (Fin.last u.length)) := simpleWalk_to_walk u x1 hsw1
  have hw2 : Walk A B u (x2 0) (x2 (Fin.last u.length)) := simpleWalk_to_walk u x2 hsw2
  -- Show (wordMods A B u).1 divides (x2 0 - x1 0)!
  have hmod_dvd : ∀ (w : List Move) (a1 b1 a2 b2 : ℤ),
      Walk A B w a1 b1 → Walk A B w a2 b2 →
      ((wordMods A B w).1 : ℤ) ∣ (a2 - a1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro a1 b1 a2 b2 _ _
      simp [wordMods]
    | append_singleton w t ih =>
      intro a1 b1 a2 b2 h1 h2
      have hsplit : ∀ a b, Walk A B (w ++ [t]) a b → ∃ z, Walk A B w a z ∧ StepValid A B t z b := by
        clear ih h1 h2
        induction w with
        | nil =>
          intro a b h
          obtain ⟨z, hz, rfl⟩ := h
          exact ⟨a, rfl, hz⟩
        | cons s ss ihs =>
          intro a b h
          obtain ⟨u, hsu, hrest⟩ := h
          obtain ⟨z, hz, htz⟩ := ihs u b hrest
          exact ⟨z, ⟨u, hsu, hz⟩, htz⟩
      obtain ⟨z1, hw1', ht1⟩ := hsplit a1 b1 h1
      obtain ⟨z2, hw2', ht2⟩ := hsplit a2 b2 h2
      have hdvd_w := ih a1 z1 a2 z2 hw1' hw2'
      obtain ⟨c, hc⟩ := hdvd_w
      have hsc := walk_scaling A B w hw1' c
      have ha2 : a1 + c * ((wordMods A B w).1 : ℤ) = a2 := by linarith
      rw [ha2] at hsc
      -- Both z2 and z1 + c * N are reached by Walk w from a2, so they are equal!
      have hdet : ∀ (v : List Move) (a b b' : ℤ), Walk A B v a b → Walk A B v a b' → b = b' := by
        intro v
        induction v with
        | nil => intro a b b' h1 h2; cases h1; cases h2; rfl
        | cons s ss ihv =>
          intro a b b' h1 h2
          obtain ⟨u1, hu1, hr1⟩ := h1
          obtain ⟨u2, hu2, hr2⟩ := h2
          have hu : u1 = u2 := by rw [← hu1.apply, ← hu2.apply]
          subst hu
          exact ihv u1 b b' hr1 hr2
      have hz : z2 = z1 + c * ((wordMods A B w).2 : ℤ) := hdet w a2 z2 _ hw2' hsc
      have ht_dvd : ((t.mIn A B : ℕ) : ℤ) ∣ (z2 - z1) := stepValid_dvd_in ht2 ht1
      rw [hz] at ht_dvd
      have hsub : z1 + c * ((wordMods A B w).2 : ℤ) - z1 = c * ((wordMods A B w).2 : ℤ) := by ring
      rw [hsub] at ht_dvd
      set M := (wordMods A B w).1
      set N := (wordMods A B w).2
      set g := Nat.gcd N (t.mIn A B)
      have hpos := wordMods_pos A B w
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hpos.2
      have hcop : Nat.Coprime (N / g) (t.mIn A B / g) := Nat.coprime_div_gcd_div_gcd hgpos
      have hm_div : ((t.mIn A B / g : ℕ) : ℤ) ∣ c := by
        have h1' : (t.mIn A B / g) * g = t.mIn A B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have h2' : (N / g) * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        obtain ⟨q, hq⟩ := ht_dvd
        have hq' : ((t.mIn A B / g : ℕ) : ℤ) * q = c * ((N / g : ℕ) : ℤ) := by
          have hg0 : (g : ℤ) ≠ 0 := by omega
          apply mul_right_cancel₀ hg0
          calc ((t.mIn A B / g : ℕ) : ℤ) * q * (g : ℤ)
              = (((t.mIn A B / g : ℕ) : ℤ) * (g : ℤ)) * q := by ring
            _ = (t.mIn A B : ℤ) * q := by rw [show ((t.mIn A B / g : ℕ) : ℤ) * (g : ℤ) = (t.mIn A B : ℤ) by exact_mod_cast h1']
            _ = c * (N : ℤ) := hq.symm
            _ = c * (((N / g : ℕ) : ℤ) * (g : ℤ)) := by rw [show ((N / g : ℕ) : ℤ) * (g : ℤ) = (N : ℤ) by exact_mod_cast h2']
            _ = c * ((N / g : ℕ) : ℤ) * (g : ℤ) := by ring
        have hcopZ : IsCoprime ((t.mIn A B / g : ℕ) : ℤ) ((N / g : ℕ) : ℤ) := by
          exact_mod_cast hcop.symm.isCoprime
        exact hcopZ.dvd_of_dvd_mul_right ⟨q, hq'.symm⟩
      obtain ⟨q', hq'⟩ := hm_div
      refine ⟨q', ?_⟩
      simp only [wordMods, List.foldl_append, List.foldl_cons, List.foldl_nil, modStep]
      change a2 - a1 = ((M * (t.mIn A B / g) : ℕ) : ℤ) * q'
      rw [hc, hq']
      push_cast
      ring
  have hx_eq : x1 (Fin.last u.length) = x2 0 := by
    simp [x1, x2]
  have hne : x1 0 ≠ x1 (Fin.last u.length) := by
    intro h
    have := hsw.1 h
    have hval := congrArg Fin.val this
    simp at hval
    have hm0 : 0 < u.length := by omega
    omega
  have hdvdM : ((wordMods A B u).1 : ℤ) ∣ (x1 (Fin.last u.length) - x1 0) := by
    rw [hx_eq]
    exact hmod_dvd u (x1 0) (x1 (Fin.last u.length)) (x2 0) (x2 (Fin.last u.length)) hw1 hw2
  have hdvdG : (Nat.gcd (wordMods A B u).1 (wordMods A B u).2 : ℤ) ∣ (x1 (Fin.last u.length) - x1 0) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hdvdM
  exact walk_evenA_not_finOrder hlen halt hw1 hne hdvdG

-- Pattern A: [a1, b1, a1, b2, a2, b2], target (0, 2) = [a1, b1]
lemma pattern_A {A B : CTData} {x : Fin 7 → ℤ}
    (hsw : SimpleWalk A B [.a1, .b1, .a1, .b2, .a2, .b2] x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have h01 : StepValid A B .a1 (x 0) (x 1) := hsw.2 0
  have h12 : StepValid A B .b1 (x 1) (x 2) := hsw.2 1
  have h23 : StepValid A B .a1 (x 2) (x 3) := hsw.2 2
  have h34 : StepValid A B .b2 (x 3) (x 4) := hsw.2 3
  have h45 : StepValid A B .a2 (x 4) (x 5) := hsw.2 4
  have h54 : StepValid A B .a1 (x 5) (x 4) := h45.inv
  have h43 : StepValid A B .b1 (x 4) (x 3) := h34.inv
  have hw : Walk A B [.a1, .b1] (x 0) (x 2) := ⟨x 1, h01, x 2, h12, rfl⟩
  have hne : x 0 ≠ x 2 := fun h => absurd (hsw.1 h) (by decide)
  have hpos := wordMods_pos A B [.a1, .b1]
  have hdvd : (Nat.gcd (wordMods A B [.a1, .b1]).1 (wordMods A B [.a1, .b1]).2 : ℤ) ∣ (x 2 - x 0) := by
    apply int_dvd_of_padicVal (Nat.gcd_pos_of_pos_left _ hpos.1) (sub_ne_zero.mpr hne.symm)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_gcd (Nat.ne_of_gt hpos.1) (Nat.ne_of_gt hpos.2)]
    rw [padicValNat_wordMods_fst, padicValNat_wordMods_snd]
    dsimp [vpWord, vpStep]
    have hne_sub : ∀ i j : Fin 7, i ≠ j → x i - x j ≠ 0 :=
      fun i j hij h => hij (hsw.1 (sub_eq_zero.mp h))
    have hd_02 : padicValNat p A.m₁ ≤ padicValInt p (x 2 - x 0) :=
      padicValInt_le_of_dvd A.hm₁ (hne_sub 2 0 (by decide)) (stepValid_dvd_in h23 h01)
    have hd_41 : padicValNat p B.m₁ ≤ padicValInt p (x 4 - x 1) :=
      padicValInt_le_of_dvd B.hm₁ (hne_sub 4 1 (by decide)) (stepValid_dvd_in h43 h12)
    have hd_52 : padicValNat p B.m₂ ≤ padicValInt p (x 5 - x 2) :=
      padicValInt_le_of_dvd B.hm₂ (hne_sub 5 2 (by decide)) (stepValid_dvd_in (hsw.2 5) h12.inv)
    have ha_50 : padicValInt p (x 4 - x 1) + padicValNat p A.m₁ =
                 padicValInt p (x 5 - x 0) + padicValNat p A.m₂ :=
      padicValInt_aff_eq A.hm₁ A.hm₂ (hne_sub 5 0 (by decide)) (hne_sub 4 1 (by decide))
        (stepValid_aff_rel h54 h01)
    have hu : min (padicValInt p (x 2 - x 5)) (padicValInt p (x 5 - x 0)) ≤
              padicValInt p (x 2 - x 0) :=
      padicValInt_ultrametric (fun h => absurd (hsw.1 h) (by decide))
        (fun h => absurd (hsw.1 h) (by decide)) (fun h => absurd (hsw.1 h) (by decide))
    rw [padicValInt_neg_sub (x 2) (x 5)] at hu
    omega
  exact walk_evenA_not_finOrder (m := 1) rfl (by intro i hi; simp at hi; interval_cases i <;> rfl) hw hne hdvd

-- Pattern B1: [a1, b1, a1, b2, a1, b1, a1], target (0, 4) = [a1, b1, a1, b2]
lemma pattern_B1 {A B : CTData} {x : Fin 8 → ℤ}
    (hsw : SimpleWalk A B [.a1, .b1, .a1, .b2, .a1, .b1, .a1] x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have h01 : StepValid A B .a1 (x 0) (x 1) := hsw.2 0
  have h12 : StepValid A B .b1 (x 1) (x 2) := hsw.2 1
  have h23 : StepValid A B .a1 (x 2) (x 3) := hsw.2 2
  have h34 : StepValid A B .b2 (x 3) (x 4) := hsw.2 3
  have h45 : StepValid A B .a1 (x 4) (x 5) := hsw.2 4
  have h56 : StepValid A B .b1 (x 5) (x 6) := hsw.2 5
  have h67 : StepValid A B .a1 (x 6) (x 7) := hsw.2 6
  have hw : Walk A B [.a1, .b1, .a1, .b2] (x 0) (x 4) :=
    ⟨x 1, h01, x 2, h12, x 3, h23, x 4, h34, rfl⟩
  have hne : x 0 ≠ x 4 := fun h => absurd (hsw.1 h) (by decide)
  have hpos := wordMods_pos A B [.a1, .b1, .a1, .b2]
  have hdvd : (Nat.gcd (wordMods A B [.a1, .b1, .a1, .b2]).1
                       (wordMods A B [.a1, .b1, .a1, .b2]).2 : ℤ) ∣ (x 4 - x 0) := by
    apply int_dvd_of_padicVal (Nat.gcd_pos_of_pos_left _ hpos.1) (sub_ne_zero.mpr hne.symm)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_gcd (Nat.ne_of_gt hpos.1) (Nat.ne_of_gt hpos.2)]
    rw [padicValNat_wordMods_fst, padicValNat_wordMods_snd]
    dsimp [vpWord, vpStep]
    have hne_sub : ∀ i j : Fin 8, i ≠ j → x i - x j ≠ 0 :=
      fun i j hij h => hij (hsw.1 (sub_eq_zero.mp h))
    have hd_40 : padicValNat p A.m₁ ≤ padicValInt p (x 4 - x 0) :=
      padicValInt_le_of_dvd A.hm₁ (hne_sub 4 0 (by decide)) (stepValid_dvd_in h45 h01)
    have hd_51 : padicValNat p B.m₁ ≤ padicValInt p (x 5 - x 1) :=
      padicValInt_le_of_dvd B.hm₁ (hne_sub 5 1 (by decide)) (stepValid_dvd_in h56 h12)
    have hd_62 : padicValNat p A.m₁ ≤ padicValInt p (x 6 - x 2) :=
      padicValInt_le_of_dvd A.hm₁ (hne_sub 6 2 (by decide)) (stepValid_dvd_in h67 h23)
    have ha_40 : padicValInt p (x 5 - x 1) + padicValNat p A.m₁ =
                 padicValInt p (x 4 - x 0) + padicValNat p A.m₂ :=
      padicValInt_aff_eq A.hm₁ A.hm₂ (hne_sub 4 0 (by decide)) (hne_sub 5 1 (by decide))
        (stepValid_aff_rel h45 h01)
    have hb_51 : padicValInt p (x 6 - x 2) + padicValNat p B.m₁ =
                 padicValInt p (x 5 - x 1) + padicValNat p B.m₂ :=
      padicValInt_aff_eq B.hm₁ B.hm₂ (hne_sub 5 1 (by decide)) (hne_sub 6 2 (by decide))
        (stepValid_aff_rel h56 h12)
    omega
  exact walk_evenA_not_finOrder (m := 2) rfl (by intro i hi; simp at hi; interval_cases i <;> rfl) hw hne hdvd

def symVal (p : ℕ) {n : ℕ} (x : Fin n → ℤ) (i j : Fin n) : ℕ :=
  match Nat.ble i.val j.val with
  | true => padicValInt p (x i - x j)
  | false => padicValInt p (x j - x i)

lemma symVal_eq_padicValInt (p : ℕ) {n : ℕ} (x : Fin n → ℤ) (i j : Fin n) :
    symVal p x i j = padicValInt p (x i - x j) := by
  dsimp [symVal]
  cases Nat.ble i.val j.val
  · exact padicValInt_neg_sub (x j) (x i)
  · rfl

lemma symVal_comm (p : ℕ) {n : ℕ} (x : Fin n → ℤ) (i j : Fin n) :
    symVal p x i j = symVal p x j i := by
  rw [symVal_eq_padicValInt, symVal_eq_padicValInt, padicValInt_neg_sub]

lemma symVal_ultrametric (p : ℕ) [Fact p.Prime] {n : ℕ} {x : Fin n → ℤ}
    (hinj : Function.Injective x) (i k j : Fin n) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    min (symVal p x i k) (symVal p x k j) ≤ symVal p x i j := by
  rw [symVal_eq_padicValInt, symVal_eq_padicValInt, symVal_eq_padicValInt]
  exact padicValInt_ultrametric (fun h => hik (hinj h)) (fun h => hkj (hinj h)) (fun h => hij (hinj h))

lemma symVal_dvd_in (p : ℕ) [Fact p.Prime] {A B : CTData} {n : ℕ} {x : Fin n → ℤ}
    (hinj : Function.Injective x) {t : Move} {i j : Fin n} {y₁ y₂ : ℤ}
    (hij : i ≠ j) (h1 : StepValid A B t (x i) y₁) (h2 : StepValid A B t (x j) y₂) :
    padicValNat p (t.mIn A B) ≤ symVal p x i j := by
  rw [symVal_eq_padicValInt]
  exact padicValInt_le_of_dvd (t.mIn_pos A B) (sub_ne_zero.mpr fun h => hij (hinj h))
    (stepValid_dvd_in h1 h2)

lemma symVal_dvd_out (p : ℕ) [Fact p.Prime] {A B : CTData} {n : ℕ} {x : Fin n → ℤ}
    (hinj : Function.Injective x) {t : Move} {i j : Fin n} {x₁ x₂ : ℤ}
    (hij : i ≠ j) (h1 : StepValid A B t x₁ (x i)) (h2 : StepValid A B t x₂ (x j)) :
    padicValNat p (t.mOut A B) ≤ symVal p x i j := by
  rw [symVal_eq_padicValInt]
  exact padicValInt_le_of_dvd (t.mOut_pos A B) (sub_ne_zero.mpr fun h => hij (hinj h))
    (stepValid_dvd_out h1 h2)

lemma symVal_aff (p : ℕ) [Fact p.Prime] {A B : CTData} {n : ℕ} {x : Fin n → ℤ}
    (hinj : Function.Injective x) {t : Move} {i i' j j' : Fin n}
    (hij : i ≠ j) (hij' : i' ≠ j')
    (h1 : StepValid A B t (x i) (x i')) (h2 : StepValid A B t (x j) (x j')) :
    symVal p x i' j' + padicValNat p (t.mIn A B) =
    symVal p x i j + padicValNat p (t.mOut A B) := by
  rw [symVal_eq_padicValInt, symVal_eq_padicValInt]
  exact padicValInt_aff_eq (t.mIn_pos A B) (t.mOut_pos A B)
    (sub_ne_zero.mpr fun h => hij (hinj h))
    (sub_ne_zero.mpr fun h => hij' (hinj h))
    (stepValid_aff_rel h1 h2)

lemma le_of_add_eq {a b c d m : ℕ} (heq : a + c = b + d) (h : m ≤ b) : m + d - c ≤ a := by omega

lemma ult_bound (p : ℕ) [Fact p.Prime] {n : ℕ} {x : Fin n → ℤ}
    (hinj : Function.Injective x) (i k j : Fin n) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    {a b : ℕ} (ha : a ≤ symVal p x i k) (hb : b ≤ symVal p x k j) :
    min a b ≤ symVal p x i j :=
  le_trans (min_le_min ha hb) (symVal_ultrametric p hinj i k j hik hkj hij)

lemma arith_B2 (u1 u2 v1 v2 : ℕ)
    (d45 d57 d67 d26 d15 d04 : ℕ)
    (h1 : v1 ≤ d45) (h2 : u2 + v1 - v2 ≤ d45)
    (h3 : min u1 d45 ≤ d57) (h4 : min u2 d57 ≤ d67)
    (h5 : v2 ≤ d26) (h6 : min u1 d67 ≤ d26)
    (h9 : d26 + v1 = d15 + v2)
    (h10 : u1 ≤ d04) (h11 : d15 + u1 = d04 + u2) :
    min (vpWord u1 u2 v1 v2 [.a1, .b1, .a1, .b2]).1
        (vpWord u1 u2 v1 v2 [.a1, .b1, .a1, .b2]).2 ≤ d04 := by
  dsimp [vpWord, vpStep]
  omega

lemma arith_B3 (u1 u2 v1 v2 : ℕ)
    (d26 d15 d14 d45 d57 d67 d36 d27 d23 d05 d04 : ℕ)
    (h1 : u1 ≤ d26) (h4 : d26 + v1 = d15 + v2)
    (h5 : u2 ≤ d14) (h6 : v1 ≤ d14)
    (h7 : v1 ≤ d45) (h8 : min d14 d15 ≤ d45)
    (h10 : d36 + v1 = d45 + v2)
    (h11 : min d45 u2 ≤ d57) (h12 : min u1 d67 ≤ d57)
    (h13 : min u1 d57 ≤ d67) (h14 : min u2 d36 ≤ d67)
    (h15 : min u2 d67 ≤ d36) (h16 : min u2 d57 ≤ d45)
    (h17 : min u1 d67 ≤ d27) (h19 : min d27 u2 ≤ d23)
    (h20 : d23 + v1 = d14 + v2) (h21 : d14 + u1 = d05 + u2)
    (h22 : min d05 d45 ≤ d04) :
    min (vpWord u1 u2 v1 v2 [.a1, .b1, .a1, .b2]).1
        (vpWord u1 u2 v1 v2 [.a1, .b1, .a1, .b2]).2 ≤ d04 := by
  have hA : min u1 (min d45 u2) ≤ d67 := le_trans (min_le_min le_rfl h11) h13
  have hB : min u2 (min u1 (min d45 u2)) ≤ d36 := le_trans (min_le_min le_rfl hA) h15
  have hC : min u1 (min u2 d36) ≤ d57 := le_trans (min_le_min le_rfl h14) h12
  have hD : min u2 (min u1 (min u2 d36)) ≤ d45 := le_trans (min_le_min le_rfl hC) h16
  have h45_lo : min u1 u2 + (v1 - v2) ≤ d45 := by
    clear h11 h12 h13 h14 h15 h16 h17 h19 h20 h21 h22 hA hC; omega
  have h67_lo : min u1 u2 ≤ d67 := by
    clear h1 h4 h5 h6 h7 h8 h11 h12 h13 h15 h16 h17 h19 h20 h21 h22 hB hC hD; omega
  have h23_lo : min u1 u2 ≤ d23 := by
    have : min (min u1 d67) u2 ≤ d23 := le_trans (min_le_min h17 le_rfl) h19
    clear h1 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h21 h22 hA hB hC hD h45_lo; omega
  clear h1 h4 h8 h10 h11 h12 h13 h14 h15 h16 h17 h19 hA hB hC hD h67_lo
  dsimp [vpWord, vpStep]
  omega

lemma arith_B4 (u1 u2 v1 v2 : ℕ)
    (d36 d45 d14 d23 d26 d56 d67 d47 d37 d05 d04 : ℕ)
    (h1 : u2 ≤ d36) (h3 : v1 ≤ d45) (h4 : d36 + v1 = d45 + v2)
    (h5 : u2 ≤ d14) (h6 : v1 ≤ d14) (h8 : d23 + v1 = d14 + v2)
    (h10 : min d23 d36 ≤ d26)
    (h11 : min d45 u2 ≤ d56) (h12 : min u1 d56 ≤ d67) (h13 : min d26 u1 ≤ d67)
    (h14 : min u2 d67 ≤ d47) (h15 : min d47 u1 ≤ d45)
    (h17 : min d36 d67 ≤ d37) (h19 : min u1 d37 ≤ d23)
    (h20 : d14 + u1 = d05 + u2) (h21 : min d05 d45 ≤ d04) :
    min (vpWord u1 u2 v1 v2 [.a1, .b1, .a1, .b2]).1
        (vpWord u1 u2 v1 v2 [.a1, .b1, .a1, .b2]).2 ≤ d04 := by
  have hA : min u1 (min d45 u2) ≤ d67 := le_trans (min_le_min le_rfl h11) h12
  have hB : min u1 (min d36 (min u1 (min d45 u2))) ≤ d23 :=
    le_trans (min_le_min le_rfl (le_trans (min_le_min le_rfl hA) h17)) h19
  have hC : min u2 (min (min d23 d36) u1) ≤ d47 :=
    le_trans (min_le_min le_rfl (le_trans (min_le_min h10 le_rfl) h13)) h14
  have hD : min (min u2 (min (min d23 d36) u1)) u1 ≤ d45 := le_trans (min_le_min hC le_rfl) h15
  have h45_lo : min u1 u2 + (v1 - v2) ≤ d45 := by
    clear h10 h11 h12 h13 h14 h15 h17 h19 h20 h21 hA hB hC; omega
  have h23_lo : min u1 u2 ≤ d23 := by
    clear h10 h11 h12 h13 h14 h15 h17 h19 h20 h21 hA hC hD; omega
  clear h1 h4 h10 h11 h12 h13 h14 h15 h17 h19 hA hB hC hD
  dsimp [vpWord, vpStep]
  omega

lemma arith_C2_hD1 (u1 u2 v1 v2 d36 d45 d26 d15 : ℕ)
    (h5 : v1 ≤ d36) (h7 : d36 + u1 = d45 + u2)
    (h22 : u1 ≤ d15) (h23 : d26 + u1 = d15 + u2)
    (hD1 : d36 ≤ d26)
    (h45_lo : min v1 (min v2 (max u2 (v2 + u2 - u1))) ≤ d45) :
    min (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).1
        (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).2 ≤ d15 := by
  rcases min_le_iff.mp h45_lo with h45a | h45b
  · clear h45_lo; dsimp [vpWord, vpStep]; omega
  · rcases min_le_iff.mp h45b with h45b1 | h45b2
    · clear h45_lo h45b; dsimp [vpWord, vpStep]; omega
    · have h45c1 : u2 ≤ d45 := le_trans (le_max_left _ _) h45b2
      have h45c2 : v2 + u2 - u1 ≤ d45 := le_trans (le_max_right _ _) h45b2
      clear h45_lo h45b h45b2; dsimp [vpWord, vpStep]; omega

lemma arith_C2_hD2a (u1 u2 v1 v2 d14 d23 d26 d15 : ℕ)
    (h9 : v2 ≤ d14) (h10 : u2 ≤ d23) (h11 : d23 + u1 = d14 + u2)
    (h20 : u2 ≤ d26) (h23 : d26 + u1 = d15 + u2)
    (hD2a : d23 ≤ d26)
    (hC_lo : min v1 (min v2 (max u1 (max u2 v1 + u1 - u2))) ≤ d26) :
    min (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).1
        (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).2 ≤ d15 := by
  rcases min_le_iff.mp hC_lo with hc1 | hc2
  · clear hC_lo; dsimp [vpWord, vpStep]; omega
  · rcases min_le_iff.mp hc2 with hc2a | hc2b
    · clear hC_lo hc2; dsimp [vpWord, vpStep]; omega
    · have hc3 : u1 ≤ d26 := le_trans (le_max_left _ _) hc2b
      have hc4 : max u2 v1 + u1 - u2 ≤ d26 := le_trans (le_max_right _ _) hc2b
      clear hC_lo hc2 hc2b; dsimp [vpWord, vpStep]; omega

lemma arith_C2 (u1 u2 v1 v2 : ℕ)
    (d56 d47 d36 d45 d14 d23 d27 d57 d37 d67 d26 d15 : ℕ)
    (h1 : v1 ≤ d56) (h2 : v2 ≤ d47) (h3 : d47 + v1 = d56 + v2)
    (h4 : u2 ≤ d36) (h5 : v1 ≤ d36) (h6 : u1 ≤ d45) (h7 : d36 + u1 = d45 + u2)
    (h8 : u1 ≤ d14) (h9 : v2 ≤ d14) (h10 : u2 ≤ d23) (h11 : d23 + u1 = d14 + u2)
    (h12 : v2 ≤ d27) (h13 : d27 + v1 = d36 + v2)
    (h14 : min d45 d47 ≤ d57) (h15 : min d23 d27 ≤ d37)
    (h16 : min d56 d57 ≤ d67) (h17 : min d36 d37 ≤ d67)
    (h18 : min d56 d67 ≤ d57) (h19 : min d47 d57 ≤ d45)
    (h20 : u2 ≤ d26) (h21 : min d27 d67 ≤ d26)
    (h22 : u1 ≤ d15) (h23 : d26 + u1 = d15 + u2) :
    min (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).1
        (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).2 ≤ d15 := by
  have hA : min d56 (min d45 d47) ≤ d67 := le_trans (min_le_min le_rfl h14) h16
  have hB : min d36 (min d23 d27) ≤ d67 := le_trans (min_le_min le_rfl h15) h17
  have hE : min d56 (min d36 (min d23 d27)) ≤ d57 := le_trans (min_le_min le_rfl hB) h18
  have hF : min d47 (min d56 (min d36 (min d23 d27))) ≤ d45 := le_trans (min_le_min le_rfl hE) h19
  have h45_lo : min v1 (min v2 (max u2 (v2 + u2 - u1))) ≤ d45 := by
    clear h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 hA hB hE; omega
  have h26_d27 : d27 ≤ d26 →
      min (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).1
          (vpWord u1 u2 v1 v2 [.a1, .b2, .a2, .b2]).2 ≤ d15 := by
    intro h27_le
    clear h1 h2 h3 h8 h9 h10 h11 h14 h15 h16 h17 h18 h19 h21 hA hB hE hF
    dsimp [vpWord, vpStep]
    omega
  rcases min_le_iff.mp h21 with h27_le | h67_le
  · exact h26_d27 h27_le
  · have hD : min d36 (min d23 d27) ≤ d26 := le_trans hB h67_le
    have hC_lo : min v1 (min v2 (max u1 (max u2 v1 + u1 - u2))) ≤ d26 := by
      have hC : min d56 (min d45 d47) ≤ d26 := le_trans hA h67_le
      clear h3 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 hA hB hE hF h67_le h45_lo h26_d27 hD
      omega
    clear h1 h2 h3 h14 h15 h16 h17 h18 h19 h21 hA hB hE hF h67_le
    rcases min_le_iff.mp hD with hD1 | hD2
    · exact arith_C2_hD1 u1 u2 v1 v2 d36 d45 d26 d15 h5 h7 h22 h23 hD1 h45_lo
    · rcases min_le_iff.mp hD2 with hD2a | hD2b
      · exact arith_C2_hD2a u1 u2 v1 v2 d14 d23 d26 d15 h9 h10 h11 h20 h23 hD2a hC_lo
      · exact h26_d27 hD2b

-- Pattern B2: [a1, b1, a1, b2, a1, b1, a2], target (0, 4) = [a1, b1, a1, b2]
lemma pattern_B2 {A B : CTData} {x : Fin 8 → ℤ}
    (hsw : SimpleWalk A B [.a1, .b1, .a1, .b2, .a1, .b1, .a2] x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have h01 : StepValid A B .a1 (x 0) (x 1) := hsw.2 0
  have h12 : StepValid A B .b1 (x 1) (x 2) := hsw.2 1
  have h23 : StepValid A B .a1 (x 2) (x 3) := hsw.2 2
  have h34 : StepValid A B .b2 (x 3) (x 4) := hsw.2 3
  have h45 : StepValid A B .a1 (x 4) (x 5) := hsw.2 4
  have h56 : StepValid A B .b1 (x 5) (x 6) := hsw.2 5
  have h67 : StepValid A B .a2 (x 6) (x 7) := hsw.2 6
  have h43 : StepValid A B .b1 (x 4) (x 3) := h34.inv
  have h76 : StepValid A B .a1 (x 7) (x 6) := h67.inv
  have hw : Walk A B [.a1, .b1, .a1, .b2] (x 0) (x 4) :=
    ⟨x 1, h01, x 2, h12, x 3, h23, x 4, h34, rfl⟩
  have hne : x 0 ≠ x 4 := fun h => absurd (hsw.1 h) (by decide)
  have hpos := wordMods_pos A B [.a1, .b1, .a1, .b2]
  have hdvd : (Nat.gcd (wordMods A B [.a1, .b1, .a1, .b2]).1
                       (wordMods A B [.a1, .b1, .a1, .b2]).2 : ℤ) ∣ (x 4 - x 0) := by
    apply int_dvd_of_padicVal (Nat.gcd_pos_of_pos_left _ hpos.1) (sub_ne_zero.mpr hne.symm)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_gcd (Nat.ne_of_gt hpos.1) (Nat.ne_of_gt hpos.2)]
    rw [padicValNat_wordMods_fst, padicValNat_wordMods_snd, ← symVal_eq_padicValInt p x 4 0, symVal_comm p x 4 0]
    have ha45 := symVal_aff p hsw.1 (by decide) (by decide) h43 h56
    have ha15 := symVal_aff p hsw.1 (by decide) (by decide) h12 h56
    have ha04 := symVal_aff p hsw.1 (by decide) (by decide) h01 h45
    refine arith_B2 (padicValNat p A.m₁) (padicValNat p A.m₂) (padicValNat p B.m₁) (padicValNat p B.m₂)
      (symVal p x 4 5) (symVal p x 5 7) (symVal p x 6 7) (symVal p x 2 6) (symVal p x 1 5) (symVal p x 0 4)
      (symVal_dvd_in p hsw.1 (by decide) h43 h56)
      (le_of_add_eq (by dsimp [Move.mIn, Move.mOut] at ha45; exact ha45.symm) (symVal_dvd_out p hsw.1 (by decide) h23 h76))
      (by rw [min_comm]; exact ult_bound p hsw.1 5 4 7 (by decide) (by decide) (by decide)
            (by rw [symVal_comm]) (by rw [symVal_comm]; exact symVal_dvd_in p hsw.1 (by decide) h76 h45))
      (ult_bound p hsw.1 6 5 7 (by decide) (by decide) (by decide)
            (by rw [symVal_comm]; exact symVal_dvd_out p hsw.1 (by decide) h45 h76) le_rfl)
      (symVal_dvd_out p hsw.1 (by decide) h12 h56)
      (ult_bound p hsw.1 2 7 6 (by decide) (by decide) (by decide)
            (symVal_dvd_in p hsw.1 (by decide) h23 h76) (by rw [symVal_comm]))
      ha15
      (symVal_dvd_in p hsw.1 (by decide) h01 h45)
      ha04
  exact walk_evenA_not_finOrder (m := 2) rfl (by intro i hi; simp at hi; interval_cases i <;> rfl) hw hne hdvd

-- Pattern B3: [a1, b1, a1, b2, a2, b1, a1], target (0, 4) = [a1, b1, a1, b2]
lemma pattern_B3 {A B : CTData} {x : Fin 8 → ℤ}
    (hsw : SimpleWalk A B [.a1, .b1, .a1, .b2, .a2, .b1, .a1] x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have h01 : StepValid A B .a1 (x 0) (x 1) := hsw.2 0
  have h12 : StepValid A B .b1 (x 1) (x 2) := hsw.2 1
  have h23 : StepValid A B .a1 (x 2) (x 3) := hsw.2 2
  have h34 : StepValid A B .b2 (x 3) (x 4) := hsw.2 3
  have h45 : StepValid A B .a2 (x 4) (x 5) := hsw.2 4
  have h56 : StepValid A B .b1 (x 5) (x 6) := hsw.2 5
  have h67 : StepValid A B .a1 (x 6) (x 7) := hsw.2 6
  have h43 : StepValid A B .b1 (x 4) (x 3) := h34.inv
  have h54 : StepValid A B .a1 (x 5) (x 4) := h45.inv
  have hw : Walk A B [.a1, .b1, .a1, .b2] (x 0) (x 4) :=
    ⟨x 1, h01, x 2, h12, x 3, h23, x 4, h34, rfl⟩
  have hne : x 0 ≠ x 4 := fun h => absurd (hsw.1 h) (by decide)
  have hpos := wordMods_pos A B [.a1, .b1, .a1, .b2]
  have hdvd : (Nat.gcd (wordMods A B [.a1, .b1, .a1, .b2]).1
                       (wordMods A B [.a1, .b1, .a1, .b2]).2 : ℤ) ∣ (x 4 - x 0) := by
    apply int_dvd_of_padicVal (Nat.gcd_pos_of_pos_left _ hpos.1) (sub_ne_zero.mpr hne.symm)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_gcd (Nat.ne_of_gt hpos.1) (Nat.ne_of_gt hpos.2)]
    rw [padicValNat_wordMods_fst, padicValNat_wordMods_snd, ← symVal_eq_padicValInt p x 4 0, symVal_comm p x 4 0]
    refine arith_B3 (padicValNat p A.m₁) (padicValNat p A.m₂) (padicValNat p B.m₁) (padicValNat p B.m₂)
      (symVal p x 2 6) (symVal p x 1 5) (symVal p x 1 4) (symVal p x 4 5) (symVal p x 5 7)
      (symVal p x 6 7) (symVal p x 3 6) (symVal p x 2 7) (symVal p x 2 3) (symVal p x 0 5) (symVal p x 0 4)
      (symVal_dvd_in p hsw.1 (by decide) h23 h67)
      (symVal_aff p hsw.1 (by decide) (by decide) h12 h56)
      (symVal_dvd_out p hsw.1 (by decide) h01 h54)
      (symVal_dvd_in p hsw.1 (by decide) h12 h43)
      (symVal_dvd_in p hsw.1 (by decide) h43 h56)
      (ult_bound p hsw.1 4 1 5 (by decide) (by decide) (by decide) (by rw [symVal_comm]) le_rfl)
      (symVal_aff p hsw.1 (by decide) (by decide) h43 h56)
      (ult_bound p hsw.1 5 4 7 (by decide) (by decide) (by decide) (by rw [symVal_comm])
        (symVal_dvd_out p hsw.1 (by decide) h54 h67))
      (ult_bound p hsw.1 5 6 7 (by decide) (by decide) (by decide)
        (symVal_dvd_in p hsw.1 (by decide) h54 h67) le_rfl)
      (ult_bound p hsw.1 6 5 7 (by decide) (by decide) (by decide)
        (by rw [symVal_comm]; exact symVal_dvd_in p hsw.1 (by decide) h54 h67) le_rfl)
      (by
        rw [min_comm]
        exact ult_bound p hsw.1 6 3 7 (by decide) (by decide) (by decide)
          (by rw [symVal_comm]) (symVal_dvd_out p hsw.1 (by decide) h23 h67))
      (ult_bound p hsw.1 3 7 6 (by decide) (by decide) (by decide)
        (symVal_dvd_out p hsw.1 (by decide) h23 h67) (by rw [symVal_comm]))
      (ult_bound p hsw.1 4 7 5 (by decide) (by decide) (by decide)
        (symVal_dvd_out p hsw.1 (by decide) h54 h67) (by rw [symVal_comm]))
      (ult_bound p hsw.1 2 6 7 (by decide) (by decide) (by decide)
        (symVal_dvd_in p hsw.1 (by decide) h23 h67) le_rfl)
      (ult_bound p hsw.1 2 7 3 (by decide) (by decide) (by decide) le_rfl
        (by rw [symVal_comm]; exact symVal_dvd_out p hsw.1 (by decide) h23 h67))
      (symVal_aff p hsw.1 (by decide) (by decide) h12 h43)
      (symVal_aff p hsw.1 (by decide) (by decide) h01 h54)
      (ult_bound p hsw.1 0 5 4 (by decide) (by decide) (by decide) le_rfl (by rw [symVal_comm]))
  exact walk_evenA_not_finOrder (m := 2) rfl (by intro i hi; simp at hi; interval_cases i <;> rfl) hw hne hdvd

-- Pattern B4: [a1, b1, a1, b2, a2, b1, a2], target (0, 4) = [a1, b1, a1, b2]
lemma pattern_B4 {A B : CTData} {x : Fin 8 → ℤ}
    (hsw : SimpleWalk A B [.a1, .b1, .a1, .b2, .a2, .b1, .a2] x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have h01 : StepValid A B .a1 (x 0) (x 1) := hsw.2 0
  have h12 : StepValid A B .b1 (x 1) (x 2) := hsw.2 1
  have h23 : StepValid A B .a1 (x 2) (x 3) := hsw.2 2
  have h34 : StepValid A B .b2 (x 3) (x 4) := hsw.2 3
  have h45 : StepValid A B .a2 (x 4) (x 5) := hsw.2 4
  have h56 : StepValid A B .b1 (x 5) (x 6) := hsw.2 5
  have h67 : StepValid A B .a2 (x 6) (x 7) := hsw.2 6
  have h43 : StepValid A B .b1 (x 4) (x 3) := h34.inv
  have h54 : StepValid A B .a1 (x 5) (x 4) := h45.inv
  have h76 : StepValid A B .a1 (x 7) (x 6) := h67.inv
  have hw : Walk A B [.a1, .b1, .a1, .b2] (x 0) (x 4) :=
    ⟨x 1, h01, x 2, h12, x 3, h23, x 4, h34, rfl⟩
  have hne : x 0 ≠ x 4 := fun h => absurd (hsw.1 h) (by decide)
  have hpos := wordMods_pos A B [.a1, .b1, .a1, .b2]
  have hdvd : (Nat.gcd (wordMods A B [.a1, .b1, .a1, .b2]).1
                       (wordMods A B [.a1, .b1, .a1, .b2]).2 : ℤ) ∣ (x 4 - x 0) := by
    apply int_dvd_of_padicVal (Nat.gcd_pos_of_pos_left _ hpos.1) (sub_ne_zero.mpr hne.symm)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_gcd (Nat.ne_of_gt hpos.1) (Nat.ne_of_gt hpos.2)]
    rw [padicValNat_wordMods_fst, padicValNat_wordMods_snd, ← symVal_eq_padicValInt p x 4 0, symVal_comm p x 4 0]
    refine arith_B4 (padicValNat p A.m₁) (padicValNat p A.m₂) (padicValNat p B.m₁) (padicValNat p B.m₂)
      (symVal p x 3 6) (symVal p x 4 5) (symVal p x 1 4) (symVal p x 2 3) (symVal p x 2 6)
      (symVal p x 5 6) (symVal p x 6 7) (symVal p x 4 7) (symVal p x 3 7) (symVal p x 0 5) (symVal p x 0 4)
      (symVal_dvd_out p hsw.1 (by decide) h23 h76)
      (symVal_dvd_in p hsw.1 (by decide) h43 h56)
      (symVal_aff p hsw.1 (by decide) (by decide) h43 h56)
      (symVal_dvd_out p hsw.1 (by decide) h01 h54)
      (symVal_dvd_in p hsw.1 (by decide) h12 h43)
      (symVal_aff p hsw.1 (by decide) (by decide) h12 h43)
      (ult_bound p hsw.1 2 3 6 (by decide) (by decide) (by decide) le_rfl le_rfl)
      (ult_bound p hsw.1 5 4 6 (by decide) (by decide) (by decide) (by rw [symVal_comm])
        (symVal_dvd_out p hsw.1 (by decide) h54 h76))
      (by
        rw [min_comm]
        exact ult_bound p hsw.1 6 5 7 (by decide) (by decide) (by decide)
          (by rw [symVal_comm]) (symVal_dvd_in p hsw.1 (by decide) h54 h76))
      (ult_bound p hsw.1 6 2 7 (by decide) (by decide) (by decide)
        (by rw [symVal_comm]) (symVal_dvd_in p hsw.1 (by decide) h23 h76))
      (ult_bound p hsw.1 4 6 7 (by decide) (by decide) (by decide)
        (symVal_dvd_out p hsw.1 (by decide) h54 h76) le_rfl)
      (ult_bound p hsw.1 4 7 5 (by decide) (by decide) (by decide) le_rfl
        (by rw [symVal_comm]; exact symVal_dvd_in p hsw.1 (by decide) h54 h76))
      (ult_bound p hsw.1 3 6 7 (by decide) (by decide) (by decide) le_rfl le_rfl)
      (ult_bound p hsw.1 2 7 3 (by decide) (by decide) (by decide)
        (symVal_dvd_in p hsw.1 (by decide) h23 h76) (by rw [symVal_comm]))
      (symVal_aff p hsw.1 (by decide) (by decide) h01 h54)
      (ult_bound p hsw.1 0 5 4 (by decide) (by decide) (by decide) le_rfl (by rw [symVal_comm]))
  exact walk_evenA_not_finOrder (m := 2) rfl (by intro i hi; simp at hi; interval_cases i <;> rfl) hw hne hdvd

-- Pattern C2: [b1, a1, b2, a2, b2, a1, b1], target (1, 5) = [a1, b2, a2, b2]
lemma pattern_C2 {A B : CTData} {x : Fin 8 → ℤ}
    (hsw : SimpleWalk A B [.b1, .a1, .b2, .a2, .b2, .a1, .b1] x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have h01 : StepValid A B .b1 (x 0) (x 1) := hsw.2 0
  have h12 : StepValid A B .a1 (x 1) (x 2) := hsw.2 1
  have h23 : StepValid A B .b2 (x 2) (x 3) := hsw.2 2
  have h34 : StepValid A B .a2 (x 3) (x 4) := hsw.2 3
  have h45 : StepValid A B .b2 (x 4) (x 5) := hsw.2 4
  have h56 : StepValid A B .a1 (x 5) (x 6) := hsw.2 5
  have h67 : StepValid A B .b1 (x 6) (x 7) := hsw.2 6
  have h32 : StepValid A B .b1 (x 3) (x 2) := h23.inv
  have h43 : StepValid A B .a1 (x 4) (x 3) := h34.inv
  have h54 : StepValid A B .b1 (x 5) (x 4) := h45.inv
  have hw : Walk A B [.a1, .b2, .a2, .b2] (x 1) (x 5) :=
    ⟨x 2, h12, x 3, h23, x 4, h34, x 5, h45, rfl⟩
  have hne : x 1 ≠ x 5 := fun h => absurd (hsw.1 h) (by decide)
  have hpos := wordMods_pos A B [.a1, .b2, .a2, .b2]
  have hdvd : (Nat.gcd (wordMods A B [.a1, .b2, .a2, .b2]).1
                       (wordMods A B [.a1, .b2, .a2, .b2]).2 : ℤ) ∣ (x 5 - x 1) := by
    apply int_dvd_of_padicVal (Nat.gcd_pos_of_pos_left _ hpos.1) (sub_ne_zero.mpr hne.symm)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_gcd (Nat.ne_of_gt hpos.1) (Nat.ne_of_gt hpos.2)]
    rw [padicValNat_wordMods_fst, padicValNat_wordMods_snd, ← symVal_eq_padicValInt p x 5 1, symVal_comm p x 5 1]
    refine arith_C2 (padicValNat p A.m₁) (padicValNat p A.m₂) (padicValNat p B.m₁) (padicValNat p B.m₂)
      (symVal p x 5 6) (symVal p x 4 7) (symVal p x 3 6) (symVal p x 4 5) (symVal p x 1 4)
      (symVal p x 2 3) (symVal p x 2 7) (symVal p x 5 7) (symVal p x 3 7) (symVal p x 6 7)
      (symVal p x 2 6) (symVal p x 1 5)
      (symVal_dvd_in p hsw.1 (by decide) h54 h67)
      (symVal_dvd_out p hsw.1 (by decide) h54 h67)
      (symVal_aff p hsw.1 (by decide) (by decide) h54 h67)
      (symVal_dvd_out p hsw.1 (by decide) h43 h56)
      (symVal_dvd_in p hsw.1 (by decide) h32 h67)
      (symVal_dvd_in p hsw.1 (by decide) h43 h56)
      (symVal_aff p hsw.1 (by decide) (by decide) h43 h56)
      (symVal_dvd_in p hsw.1 (by decide) h12 h43)
      (symVal_dvd_out p hsw.1 (by decide) h01 h54)
      (symVal_dvd_out p hsw.1 (by decide) h12 h43)
      (symVal_aff p hsw.1 (by decide) (by decide) h12 h43)
      (symVal_dvd_out p hsw.1 (by decide) h32 h67)
      (symVal_aff p hsw.1 (by decide) (by decide) h32 h67)
      (ult_bound p hsw.1 5 4 7 (by decide) (by decide) (by decide) (by rw [symVal_comm]) le_rfl)
      (ult_bound p hsw.1 3 2 7 (by decide) (by decide) (by decide) (by rw [symVal_comm]) le_rfl)
      (ult_bound p hsw.1 6 5 7 (by decide) (by decide) (by decide) (by rw [symVal_comm]) le_rfl)
      (ult_bound p hsw.1 6 3 7 (by decide) (by decide) (by decide) (by rw [symVal_comm]) le_rfl)
      (ult_bound p hsw.1 5 6 7 (by decide) (by decide) (by decide) le_rfl le_rfl)
      (ult_bound p hsw.1 4 7 5 (by decide) (by decide) (by decide) le_rfl (by rw [symVal_comm]))
      (symVal_dvd_out p hsw.1 (by decide) h12 h56)
      (ult_bound p hsw.1 2 7 6 (by decide) (by decide) (by decide) le_rfl (by rw [symVal_comm]))
      (symVal_dvd_in p hsw.1 (by decide) h12 h56)
      (symVal_aff p hsw.1 (by decide) (by decide) h12 h56)
  exact walk_evenA_not_finOrder (m := 2) rfl (by intro i hi; simp at hi; interval_cases i <;> rfl) hw hne hdvd

-- Symmetries on SimpleWalk
lemma stepValid_swapA {A B : CTData} {t : Move} {x y : ℤ} (h : StepValid A B t x y) :
    StepValid A.swap B t.swapA x y := by
  cases t <;> exact h

lemma stepValid_swapB {A B : CTData} {t : Move} {x y : ℤ} (h : StepValid A B t x y) :
    StepValid A B.swap t.swapB x y := by
  cases t <;> exact h

lemma stepValid_swapAB {A B : CTData} {t : Move} {x y : ℤ} (h : StepValid A B t x y) :
    StepValid B A t.swapAB x y := by
  cases t <;> exact h

lemma simpleWalk_map {A B A' B' : CTData} (f : Move → Move)
    (hf : ∀ t x y, StepValid A B t x y → StepValid A' B' (f t) x y)
    {w : List Move} {x : Fin (w.length + 1) → ℤ}
    (hsw : SimpleWalk A B w x) :
    SimpleWalk A' B' (w.map f) (fun i => x ⟨i.val, by have := i.isLt; simp at this; omega⟩) := by
  refine ⟨fun i j hij => Fin.ext (by have := hsw.1 hij; simpa using congrArg Fin.val this), ?_⟩
  intro i
  have hi : i.val < w.length := by simpa using i.isLt
  have hget : (w.map f).get i = f (w.get ⟨i.val, hi⟩) := by simp [List.get_eq_getElem]
  rw [hget]
  exact hf _ _ _ (hsw.2 ⟨i.val, hi⟩)

lemma simpleWalk_rev {A B : CTData} {w : List Move} {x : Fin (w.length + 1) → ℤ}
    (hsw : SimpleWalk A B w x) :
    SimpleWalk A B (w.reverse.map Move.inv) (fun i => x ⟨w.length - i.val, by omega⟩) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · have h1 := congrArg Fin.val (hsw.1 hij)
    simp only at h1
    have hi : i.val ≤ w.length := by have := i.isLt; simp at this; omega
    have hj : j.val ≤ w.length := by have := j.isLt; simp at this; omega
    exact Fin.ext (by omega)
  · intro i
    have hi : i.val < w.length := by simpa using i.isLt
    have hget : (w.reverse.map Move.inv).get i = (w.get ⟨w.length - 1 - i.val, by omega⟩).inv := by
      simp [List.get_eq_getElem, List.getElem_reverse]
    rw [hget]
    have hs := (hsw.2 ⟨w.length - 1 - i.val, by omega⟩).inv
    have hidx1 : (⟨w.length - 1 - i.val, by omega⟩ : Fin w.length).succ =
                 ⟨w.length - i.val, by omega⟩ := Fin.ext (by simp; omega)
    have hidx2 : (⟨w.length - 1 - i.val, by omega⟩ : Fin w.length).castSucc =
                 ⟨w.length - (i.val + 1), by omega⟩ := Fin.ext (by simp; omega)
    simpa [hidx1, hidx2] using hs

lemma simpleWalk_slice {A B : CTData} {w : List Move} {x : Fin (w.length + 1) → ℤ}
    (hsw : SimpleWalk A B w x) (s len : ℕ) (hlen : s + len ≤ w.length) :
    ∃ y : Fin (((w.drop s).take len).length + 1) → ℤ,
      SimpleWalk A B ((w.drop s).take len) y := by
  have hL : ((w.drop s).take len).length = len := by simp; omega
  refine ⟨fun i => x ⟨s + i.val, by omega⟩, ?_, ?_⟩
  · intro i j hij
    have h1 := congrArg Fin.val (hsw.1 hij)
    simp only at h1
    exact Fin.ext (by omega)
  · intro i
    have hi : i.val < len := by omega
    have hget : ((w.drop s).take len).get i = w.get ⟨s + i.val, by omega⟩ := by
      simp [List.get_eq_getElem]
    rw [hget]
    have hidx1 : (⟨s + i.val, by omega⟩ : Fin w.length).castSucc =
                 ⟨s + i.val, by omega⟩ := Fin.ext rfl
    have hidx2 : (⟨s + i.val, by omega⟩ : Fin w.length).succ =
                 ⟨s + (i.val + 1), by omega⟩ := Fin.ext (by simp; omega)
    simpa [hidx1, hidx2] using hsw.2 ⟨s + i.val, by omega⟩

def applySym (sa sb sab rev : Bool) (w : List Move) : List Move :=
  let w1 := if rev then w.reverse.map Move.inv else w
  let w2 := if sa then w1.map Move.swapA else w1
  let w3 := if sb then w2.map Move.swapB else w2
  if sab then w3.map Move.swapAB else w3

def isCanonicalForbidden : List Move → Bool
  | [.a1, .b1, .a1, .b1] => true
  | [.a1, .b1, .a2, .b2, .a1, .b1, .a2, .b2] => true
  | [.a1, .b1, .a1, .b2, .a2, .b2] => true
  | [.a1, .b1, .a1, .b2, .a1, .b1, .a1] => true
  | [.a1, .b1, .a1, .b2, .a1, .b1, .a2] => true
  | [.a1, .b1, .a1, .b2, .a2, .b1, .a1] => true
  | [.a1, .b1, .a1, .b2, .a2, .b1, .a2] => true
  | [.b1, .a1, .b2, .a2, .b2, .a1, .b1] => true
  | _ => false

lemma no_canonicalForbidden {A B : CTData} {w : List Move}
    (hforb : isCanonicalForbidden w = true)
    {x : Fin (w.length + 1) → ℤ} (hsw : SimpleWalk A B w x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  match w, hforb with
  | [.a1, .b1, .a1, .b1], _ =>
    exact pattern_sq (u := [.a1, .b1]) (m := 1) (by decide) rfl
      (by intro i hi; simp at hi; interval_cases i <;> rfl) hsw
  | [.a1, .b1, .a2, .b2, .a1, .b1, .a2, .b2], _ =>
    exact pattern_sq (u := [.a1, .b1, .a2, .b2]) (m := 2) (by decide) rfl
      (by intro i hi; simp at hi; interval_cases i <;> rfl) hsw
  | [.a1, .b1, .a1, .b2, .a2, .b2], _ => exact pattern_A hsw
  | [.a1, .b1, .a1, .b2, .a1, .b1, .a1], _ => exact pattern_B1 hsw
  | [.a1, .b1, .a1, .b2, .a1, .b1, .a2], _ => exact pattern_B2 hsw
  | [.a1, .b1, .a1, .b2, .a2, .b1, .a1], _ => exact pattern_B3 hsw
  | [.a1, .b1, .a1, .b2, .a2, .b1, .a2], _ => exact pattern_B4 hsw
  | [.b1, .a1, .b2, .a2, .b2, .a1, .b1], _ => exact pattern_C2 hsw

lemma no_symForbidden {A B : CTData} {w : List Move} (sa sb sab rev : Bool)
    (hforb : isCanonicalForbidden (applySym sa sb sab rev w) = true)
    {x : Fin (w.length + 1) → ℤ} (hsw : SimpleWalk A B w x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  let w1 := if rev then w.reverse.map Move.inv else w
  have h1 : ∃ y1, SimpleWalk A B w1 y1 := by
    dsimp [w1]
    cases rev
    · exact ⟨x, hsw⟩
    · exact ⟨_, simpleWalk_rev hsw⟩
  obtain ⟨y1, hy1⟩ := h1
  let w2 := if sa then w1.map Move.swapA else w1
  have h2 : ∃ A2 : CTData, A2.σ = A.σ ∧ ∃ y2, SimpleWalk A2 B w2 y2 := by
    dsimp [w2]
    cases sa
    · exact ⟨A, rfl, y1, hy1⟩
    · exact ⟨A.swap, rfl, _, simpleWalk_map Move.swapA (fun _ _ _ h => stepValid_swapA h) hy1⟩
  obtain ⟨A2, hA2, y2, hy2⟩ := h2
  let w3 := if sb then w2.map Move.swapB else w2
  have h3 : ∃ B3 : CTData, B3.σ = B.σ ∧ ∃ y3, SimpleWalk A2 B3 w3 y3 := by
    dsimp [w3]
    cases sb
    · exact ⟨B, rfl, y2, hy2⟩
    · exact ⟨B.swap, rfl, _, simpleWalk_map Move.swapB (fun _ _ _ h => stepValid_swapB h) hy2⟩
  obtain ⟨B3, hB3, y3, hy3⟩ := h3
  cases sab
  · intro hfin
    have hfin' : IsOfFinOrder (A2.σ * B3.σ) := by rwa [hA2, hB3]
    exact no_canonicalForbidden hforb hy3 hfin'
  · intro hfin
    have hfin' : IsOfFinOrder (B3.σ * A2.σ) := by
      rw [hA2, hB3]
      exact isOfFinOrder_mul_comm_invol A.invol hfin
    have hy4 := simpleWalk_map Move.swapAB (fun _ _ _ h => stepValid_swapAB h) hy3
    exact no_canonicalForbidden hforb hy4 hfin'

def checkSym (w : List Move) : Bool :=
  [false, true].any fun sa =>
  [false, true].any fun sb =>
  [false, true].any fun sab =>
  [false, true].any fun rev =>
    isCanonicalForbidden (applySym sa sb sab rev w)

def checkWord8 (w : List Move) : Bool :=
  (List.range 9).any fun s =>
  (List.range 9).any fun len =>
    (s + len ≤ 8) && checkSym ((w.drop s).take len)

def mkWord8 (c2 c3 c4 c5 c6 c7 : Bool) : List Move :=
  [.a1, .b1,
   if c2 then .a1 else .a2,
   if c3 then .b1 else .b2,
   if c4 then .a1 else .a2,
   if c5 then .b1 else .b2,
   if c6 then .a1 else .a2,
   if c7 then .b1 else .b2]

lemma all_word8_forbidden :
    ∀ c2 c3 c4 c5 c6 c7 : Bool, checkWord8 (mkWord8 c2 c3 c4 c5 c6 c7) = true := by
  decide

lemma no_simpleWalk_mkWord8 {A B : CTData} (c2 c3 c4 c5 c6 c7 : Bool)
    {x : Fin ((mkWord8 c2 c3 c4 c5 c6 c7).length + 1) → ℤ}
    (hsw : SimpleWalk A B (mkWord8 c2 c3 c4 c5 c6 c7) x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  have hchk := all_word8_forbidden c2 c3 c4 c5 c6 c7
  simp only [checkWord8, checkSym, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨s, _, len, _, hle, sa, _, sb, _, sab, _, rev, _, hforb⟩ := hchk
  have hlen : s + len ≤ (mkWord8 c2 c3 c4 c5 c6 c7).length := by simpa [mkWord8] using hle
  obtain ⟨y, hy⟩ := simpleWalk_slice hsw s len hlen
  exact no_symForbidden sa sb sab rev hforb hy

lemma no_simpleWalk_alt8 {A B : CTData} {w : List Move}
    (hlen : w.length = 8)
    (halt : ∀ i : Fin 7, (w.get ⟨i.val, by omega⟩).isA ≠ (w.get ⟨i.val + 1, by omega⟩).isA)
    {x : Fin (w.length + 1) → ℤ} (hsw : SimpleWalk A B w x) :
    ¬ IsOfFinOrder (A.σ * B.σ) := by
  match w, hlen with
  | [m0, m1, m2, m3, m4, m5, m6, m7], _ =>
    -- WLOG m0 is A (else swapAB), then m0 = a1 (else swapA), m1 = b1 (else swapB)
    have h_startA : ∀ (A' B' : CTData) (n0 n1 n2 n3 n4 n5 n6 n7 : Move)
        (y : Fin 9 → ℤ),
        SimpleWalk A' B' [n0, n1, n2, n3, n4, n5, n6, n7] y →
        n0.isA = true → n1.isA = false → n2.isA = true → n3.isA = false →
        n4.isA = true → n5.isA = false → n6.isA = true → n7.isA = false →
        ¬ IsOfFinOrder (A'.σ * B'.σ) := by
      intro A' B' n0 n1 n2 n3 n4 n5 n6 n7 y hy h0 h1 h2 h3 h4 h5 h6 h7
      have h_a1b1 : ∀ (A'' B'' : CTData) (k2 k3 k4 k5 k6 k7 : Move) (z : Fin 9 → ℤ),
          SimpleWalk A'' B'' [.a1, .b1, k2, k3, k4, k5, k6, k7] z →
          k2.isA = true → k3.isA = false → k4.isA = true → k5.isA = false →
          k6.isA = true → k7.isA = false → ¬ IsOfFinOrder (A''.σ * B''.σ) := by
        intro A'' B'' k2 k3 k4 k5 k6 k7 z hz hk2 hk3 hk4 hk5 hk6 hk7
        have eq2 : k2 = if (k2 == .a1) then .a1 else .a2 := by cases k2 <;> simp [Move.isA] at hk2 ⊢
        have eq3 : k3 = if (k3 == .b1) then .b1 else .b2 := by cases k3 <;> simp [Move.isA] at hk3 ⊢
        have eq4 : k4 = if (k4 == .a1) then .a1 else .a2 := by cases k4 <;> simp [Move.isA] at hk4 ⊢
        have eq5 : k5 = if (k5 == .b1) then .b1 else .b2 := by cases k5 <;> simp [Move.isA] at hk5 ⊢
        have eq6 : k6 = if (k6 == .a1) then .a1 else .a2 := by cases k6 <;> simp [Move.isA] at hk6 ⊢
        have eq7 : k7 = if (k7 == .b1) then .b1 else .b2 := by cases k7 <;> simp [Move.isA] at hk7 ⊢
        rw [eq2, eq3, eq4, eq5, eq6, eq7] at hz
        exact no_simpleWalk_mkWord8 _ _ _ _ _ _ hz
      have h_a1 : ∀ (A'' B'' : CTData) (k1 k2 k3 k4 k5 k6 k7 : Move) (z : Fin 9 → ℤ),
          SimpleWalk A'' B'' [.a1, k1, k2, k3, k4, k5, k6, k7] z →
          k1.isA = false → k2.isA = true → k3.isA = false → k4.isA = true →
          k5.isA = false → k6.isA = true → k7.isA = false → ¬ IsOfFinOrder (A''.σ * B''.σ) := by
        intro A'' B'' k1 k2 k3 k4 k5 k6 k7 z hz hk1 hk2 hk3 hk4 hk5 hk6 hk7
        cases k1
        · simp [Move.isA] at hk1
        · simp [Move.isA] at hk1
        · exact h_a1b1 A'' B'' k2 k3 k4 k5 k6 k7 z hz hk2 hk3 hk4 hk5 hk6 hk7
        · have hz' := simpleWalk_map Move.swapB (fun _ _ _ h => stepValid_swapB h) hz
          have := h_a1b1 A'' B''.swap k2.swapB k3.swapB k4.swapB k5.swapB k6.swapB k7.swapB _ hz'
            (by cases k2 <;> simp [Move.isA, Move.swapB] at hk2 ⊢)
            (by cases k3 <;> simp [Move.isA, Move.swapB] at hk3 ⊢)
            (by cases k4 <;> simp [Move.isA, Move.swapB] at hk4 ⊢)
            (by cases k5 <;> simp [Move.isA, Move.swapB] at hk5 ⊢)
            (by cases k6 <;> simp [Move.isA, Move.swapB] at hk6 ⊢)
            (by cases k7 <;> simp [Move.isA, Move.swapB] at hk7 ⊢)
          exact this
      cases n0
      · exact h_a1 A' B' n1 n2 n3 n4 n5 n6 n7 y hy h1 h2 h3 h4 h5 h6 h7
      · have hy' := simpleWalk_map Move.swapA (fun _ _ _ h => stepValid_swapA h) hy
        exact h_a1 A'.swap B' n1.swapA n2.swapA n3.swapA n4.swapA n5.swapA n6.swapA n7.swapA _ hy'
          (by cases n1 <;> simp [Move.isA, Move.swapA] at h1 ⊢)
          (by cases n2 <;> simp [Move.isA, Move.swapA] at h2 ⊢)
          (by cases n3 <;> simp [Move.isA, Move.swapA] at h3 ⊢)
          (by cases n4 <;> simp [Move.isA, Move.swapA] at h4 ⊢)
          (by cases n5 <;> simp [Move.isA, Move.swapA] at h5 ⊢)
          (by cases n6 <;> simp [Move.isA, Move.swapA] at h6 ⊢)
          (by cases n7 <;> simp [Move.isA, Move.swapA] at h7 ⊢)
      · simp [Move.isA] at h0
      · simp [Move.isA] at h0
    have ha01 := halt 0; have ha12 := halt 1; have ha23 := halt 2
    have ha34 := halt 3; have ha45 := halt 4; have ha56 := halt 5; have ha67 := halt 6
    simp only [List.get_eq_getElem] at ha01 ha12 ha23 ha34 ha45 ha56 ha67
    cases h0 : m0.isA
    · -- m0 is B, apply swapAB
      have hsw' := simpleWalk_map Move.swapAB (fun _ _ _ h => stepValid_swapAB h) hsw
      intro hfin
      have hfin' := isOfFinOrder_mul_comm_invol A.invol hfin
      have h1 : m1.isA = true := by cases hm : m1.isA <;> simp_all
      have h2 : m2.isA = false := by cases hm : m2.isA <;> simp_all
      have h3 : m3.isA = true := by cases hm : m3.isA <;> simp_all
      have h4 : m4.isA = false := by cases hm : m4.isA <;> simp_all
      have h5 : m5.isA = true := by cases hm : m5.isA <;> simp_all
      have h6 : m6.isA = false := by cases hm : m6.isA <;> simp_all
      have h7 : m7.isA = true := by cases hm : m7.isA <;> simp_all
      exact h_startA B A m0.swapAB m1.swapAB m2.swapAB m3.swapAB m4.swapAB m5.swapAB m6.swapAB m7.swapAB _ hsw'
        (by cases m0 <;> simp [Move.isA, Move.swapAB] at h0 ⊢)
        (by cases m1 <;> simp [Move.isA, Move.swapAB] at h1 ⊢)
        (by cases m2 <;> simp [Move.isA, Move.swapAB] at h2 ⊢)
        (by cases m3 <;> simp [Move.isA, Move.swapAB] at h3 ⊢)
        (by cases m4 <;> simp [Move.isA, Move.swapAB] at h4 ⊢)
        (by cases m5 <;> simp [Move.isA, Move.swapAB] at h5 ⊢)
        (by cases m6 <;> simp [Move.isA, Move.swapAB] at h6 ⊢)
        (by cases m7 <;> simp [Move.isA, Move.swapAB] at h7 ⊢) hfin'
    · have h1 : m1.isA = false := by cases hm : m1.isA <;> simp_all
      have h2 : m2.isA = true := by cases hm : m2.isA <;> simp_all
      have h3 : m3.isA = false := by cases hm : m3.isA <;> simp_all
      have h4 : m4.isA = true := by cases hm : m4.isA <;> simp_all
      have h5 : m5.isA = false := by cases hm : m5.isA <;> simp_all
      have h6 : m6.isA = true := by cases hm : m6.isA <;> simp_all
      have h7 : m7.isA = false := by cases hm : m7.isA <;> simp_all
      exact h_startA A B m0 m1 m2 m3 m4 m5 m6 m7 x hsw h0 h1 h2 h3 h4 h5 h6 h7

-- Orbit bound via alternating sequence seq : ℤ → ℤ
lemma stepValid_of_ne_A (A B : CTData) {x : ℤ} (h : A.σ x ≠ x) :
    ∃ t : Move, t.isA = true ∧ StepValid A B t x (A.σ x) := by
  by_cases h1 : ∃ k : ℤ, x = (A.r₁ : ℤ) + k * A.m₁
  · obtain ⟨k, rfl⟩ := h1
    exact ⟨.a1, rfl, k, rfl, A.hforth k⟩
  · by_cases h2 : ∃ k : ℤ, x = (A.r₂ : ℤ) + k * A.m₂
    · obtain ⟨k, rfl⟩ := h2
      exact ⟨.a2, rfl, k, rfl, A.hback k⟩
    · exact absurd (A.haway x (fun k => ⟨fun hx => h1 ⟨k, hx⟩, fun hx => h2 ⟨k, hx⟩⟩)) h

lemma stepValid_of_ne_B (A B : CTData) {x : ℤ} (h : B.σ x ≠ x) :
    ∃ t : Move, t.isA = false ∧ StepValid A B t x (B.σ x) := by
  by_cases h1 : ∃ k : ℤ, x = (B.r₁ : ℤ) + k * B.m₁
  · obtain ⟨k, rfl⟩ := h1
    exact ⟨.b1, rfl, k, rfl, B.hforth k⟩
  · by_cases h2 : ∃ k : ℤ, x = (B.r₂ : ℤ) + k * B.m₂
    · obtain ⟨k, rfl⟩ := h2
      exact ⟨.b2, rfl, k, rfl, B.hback k⟩
    · exact absurd (B.haway x (fun k => ⟨fun hx => h1 ⟨k, hx⟩, fun hx => h2 ⟨k, hx⟩⟩)) h

lemma no_alt_chain8 {A B : CTData} (hfin : IsOfFinOrder (A.σ * B.σ))
    (startA : Bool) (z : Fin 9 → ℤ) (hinj : Function.Injective z)
    (hstep : ∀ i : Fin 8,
      z i.succ = (if (startA == (i.val % 2 == 0)) then A.σ else B.σ) (z i.castSucc)) :
    False := by
  have hex : ∀ i : Fin 8, ∃ t : Move,
      t.isA = (startA == (i.val % 2 == 0)) ∧ StepValid A B t (z i.castSucc) (z i.succ) := by
    intro i
    have hne : z i.succ ≠ z i.castSucc := fun h => by
      have := congrArg Fin.val (hinj h)
      simp at this
    rw [hstep i] at hne ⊢
    cases hcond : (startA == (i.val % 2 == 0))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      exact stepValid_of_ne_B A B hne
    · simp only [hcond, ↓reduceIte] at hne ⊢
      exact stepValid_of_ne_A A B hne
  choose f hfA hfS using hex
  let w : List Move := List.ofFn f
  have hlen : w.length = 8 := List.length_ofFn
  have halt : ∀ i : Fin 7, (w.get ⟨i.val, by omega⟩).isA ≠ (w.get ⟨i.val + 1, by omega⟩).isA := by
    intro i
    have h1 : w.get ⟨i.val, by omega⟩ = f i.castSucc := by
      simp only [w, List.get_eq_getElem]; fin_cases i <;> rfl
    have h2 : w.get ⟨i.val + 1, by omega⟩ = f i.succ := by
      simp only [w, List.get_eq_getElem]; fin_cases i <;> rfl
    rw [h1, h2, hfA, hfA]
    fin_cases i <;> cases startA <;> decide
  let z' : Fin (w.length + 1) → ℤ := fun i => z (i.cast (by omega))
  have hsw : SimpleWalk A B w z' := by
    refine ⟨fun i j hij => Fin.ext (by have := congrArg Fin.val (hinj hij); simpa using this), ?_⟩
    intro i
    have hget : w.get i = f (i.cast hlen) := by
      simp only [w, List.get_eq_getElem]
      have : i = (i.cast hlen).cast hlen.symm := by ext; rfl
      generalize h : i.cast hlen = j
      have hv : i.val = j.val := by rw [← h]; rfl
      simp only [hv]
      fin_cases j <;> rfl
    rw [hget]
    exact hfS (i.cast hlen)
  exact no_simpleWalk_alt8 hlen (fun i => halt i) hsw hfin

def altSeq (A B : CTData) (x : ℤ) (n : ℤ) : ℤ :=
  if n % 2 = 0 then ((A.σ * B.σ) ^ (n / 2)) x
  else B.σ (((A.σ * B.σ) ^ (n / 2)) x)

lemma altSeq_step_fwd (A B : CTData) (x n : ℤ) :
    altSeq A B x (n + 1) = (if n % 2 = 0 then B.σ else A.σ) (altSeq A B x n) := by
  dsimp [altSeq]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    simp [h, h1, hdiv]
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hdiv : (n + 1) / 2 = 1 + n / 2 := by omega
    simp only [h, h1, ↓reduceIte, hdiv]
    rw [zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

lemma altSeq_step_bwd (A B : CTData) (x n : ℤ) :
    altSeq A B x (n - 1) = (if n % 2 = 0 then A.σ else B.σ) (altSeq A B x n) := by
  have hf := altSeq_step_fwd A B x (n - 1)
  have hsub : n - 1 + 1 = n := by ring
  rw [hsub] at hf
  by_cases h : n % 2 = 0
  · have h1 : (n - 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte] at hf ⊢
    rw [hf]
    change _ = (A.σ * A.σ) (altSeq A B x (n - 1))
    rw [A.invol]; rfl
  · have h1 : (n - 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte] at hf ⊢
    rw [hf]
    change _ = (B.σ * B.σ) (altSeq A B x (n - 1))
    rw [B.invol]; rfl

lemma altSeq_reflect_fwd (A B : CTData) (x m : ℤ)
    (hm : altSeq A B x (m + 1) = altSeq A B x m) :
    ∀ t : ℤ, altSeq A B x (m + 1 + t) = altSeq A B x (m - t) := by
  have hnat : ∀ k : ℕ, altSeq A B x (m + 1 + k) = altSeq A B x (m - k) := by
    intro k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      have h1 : m + 1 + ((k + 1 : ℕ) : ℤ) = (m + 1 + (k : ℤ)) + 1 := by push_cast; ring
      have h2 : m - ((k + 1 : ℕ) : ℤ) = (m - (k : ℤ)) - 1 := by push_cast; ring
      rw [h1, h2, altSeq_step_fwd, altSeq_step_bwd, ih]
      by_cases hp : (m + 1 + (k : ℤ)) % 2 = 0
      · have hp' : (m - (k : ℤ)) % 2 ≠ 0 := by omega
        simp [hp, hp']
      · have hp' : (m - (k : ℤ)) % 2 = 0 := by omega
        simp [hp, hp']
  intro t
  rcases le_or_gt 0 t with ht | ht
  · lift t to ℕ using ht
    exact hnat t
  · set k : ℕ := (-t - 1).toNat
    have hk : t = -(k : ℤ) - 1 := by omega
    have h1 : m + 1 + t = m - (k : ℤ) := by omega
    have h2 : m - t = m + 1 + (k : ℤ) := by omega
    rw [h1, h2]
    exact (hnat k).symm

lemma altSeq_midpoint (A B : CTData) (x : ℤ) {i j : ℤ} (hij : i < j)
    (hodd : (i + j) % 2 ≠ 0) (heq : altSeq A B x i = altSeq A B x j) :
    ∃ m : ℤ, i ≤ m ∧ m < j ∧ altSeq A B x (m + 1) = altSeq A B x m := by
  set d : ℕ := ((j - i - 1) / 2).toNat
  set m : ℤ := i + (d : ℤ)
  have hm_eq : m + 1 + (d : ℤ) = j := by omega
  have hm_lo : i ≤ m := by omega
  have hm_hi : m < j := by omega
  refine ⟨m, hm_lo, hm_hi, ?_⟩
  have hdesc : ∀ k : ℕ, k ≤ d → altSeq A B x (m - (k : ℤ)) = altSeq A B x (m + 1 + (k : ℤ)) →
      altSeq A B x (m + 1) = altSeq A B x m := by
    intro k
    induction k with
    | zero => intro _ h; simpa using h.symm
    | succ k ih =>
      intro hkd h
      apply ih (by omega)
      have h1 : m - (k : ℤ) = (m - ((k + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      have h2 : m + 1 + (k : ℤ) = (m + 1 + ((k + 1 : ℕ) : ℤ)) - 1 := by push_cast; ring
      rw [h1, h2, altSeq_step_fwd, altSeq_step_bwd, h]
      by_cases hp : (m - ((k + 1 : ℕ) : ℤ)) % 2 = 0
      · have hp' : (m + 1 + ((k + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
        simp only [hp, hp', ↓reduceIte]
      · have hp' : (m + 1 + ((k + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
        simp only [hp, hp', ↓reduceIte]
  apply hdesc d le_rfl
  have hmi : m - (d : ℤ) = i := by omega
  rw [hmi, hm_eq]
  exact heq

lemma altSeq_even_diff_pow (A B : CTData) (x : ℤ) {i j : ℤ}
    (heven : (i + j) % 2 = 0) (heq : altSeq A B x i = altSeq A B x j) :
    ((A.σ * B.σ) ^ ((j - i) / 2)) x = x := by
  set f := A.σ * B.σ
  have hpow : (f ^ (i / 2)) x = (f ^ (j / 2)) x := by
    dsimp [altSeq] at heq
    by_cases hi : i % 2 = 0
    · have hj : j % 2 = 0 := by omega
      simpa [hi, hj, f] using heq
    · have hj : j % 2 ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte] at heq
      exact B.σ.injective heq
  have hsub : (j - i) / 2 = j / 2 - i / 2 := by omega
  rw [hsub]
  change (f ^ (j / 2 - i / 2)) x = x
  rw [zpow_sub, Equiv.Perm.mul_apply]
  have h3 : ((f ^ (i / 2))⁻¹ : Equiv.Perm ℤ) ((f ^ (j / 2)) x) = x := by
    rw [← hpow]
    change ((f ^ (i / 2))⁻¹ * (f ^ (i / 2))) x = x
    simp
  have h4 : (f ^ (j / 2)) (((f ^ (i / 2))⁻¹ : Equiv.Perm ℤ) x) =
            ((f ^ (i / 2))⁻¹ : Equiv.Perm ℤ) ((f ^ (j / 2)) x) := by
    change (f ^ (j / 2) * (f ^ (i / 2))⁻¹) x = ((f ^ (i / 2))⁻¹ * f ^ (j / 2)) x
    rw [← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
  rw [h4, h3]

lemma orbit_le_8 (A B : CTData) (hfin : IsOfFinOrder (A.σ * B.σ)) (x : ℤ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ ((A.σ * B.σ) ^ d) x = x := by
  by_contra hnone
  push Not at hnone
  have hne_zpow : ∀ r : ℤ, 1 ≤ r → r ≤ 8 → ((A.σ * B.σ) ^ r) x ≠ x := by
    intro r hr1 hr8
    lift r to ℕ using (by omega)
    simpa using hnone r (by omega) (by omega)
  by_cases hbounce : ∃ n : ℤ, altSeq A B x (n + 1) = altSeq A B x n
  · obtain ⟨n₀, hn₀⟩ := hbounce
    -- Since A.σ * B.σ has finite order D > 0, altSeq is periodic with period 2*D, so n₀ + 2*D is also a bounce!
    have hfin' := isOfFinOrder_iff_pow_eq_one.mp hfin
    obtain ⟨D, hD, hpowD⟩ := hfin'
    have hper : ∀ n : ℤ, altSeq A B x (n + 2 * (D : ℤ)) = altSeq A B x n := by
      intro n
      dsimp [altSeq]
      have hmod : (n + 2 * (D : ℤ)) % 2 = n % 2 := by omega
      have hdiv : (n + 2 * (D : ℤ)) / 2 = n / 2 + (D : ℤ) := by omega
      rw [hmod, hdiv, zpow_add, zpow_natCast, hpowD, mul_one]
    have hex_k : ∃ k : ℕ, 1 ≤ k ∧ altSeq A B x (n₀ + (k : ℤ) + 1) = altSeq A B x (n₀ + (k : ℤ)) := by
      refine ⟨2 * D, by omega, ?_⟩
      have h1 : n₀ + ((2 * D : ℕ) : ℤ) + 1 = (n₀ + 1) + 2 * (D : ℤ) := by push_cast; ring
      have h2 : n₀ + ((2 * D : ℕ) : ℤ) = n₀ + 2 * (D : ℤ) := by push_cast; ring
      rw [h1, h2, hper, hper, hn₀]
    classical
    let k := Nat.find hex_k
    have hk_spec : 1 ≤ k ∧ altSeq A B x (n₀ + (k : ℤ) + 1) = altSeq A B x (n₀ + (k : ℤ)) :=
      Nat.find_spec hex_k
    have hk_min : ∀ j : ℕ, 1 ≤ j → j < k →
        altSeq A B x (n₀ + (j : ℤ) + 1) ≠ altSeq A B x (n₀ + (j : ℤ)) := by
      intro j hj1 hjk h
      exact Nat.find_min hex_k hjk ⟨hj1, h⟩
    by_cases hk8 : k ≤ 8
    · -- Two reflections at n₀ and n₀ + k give period 2 * k!
      have h2k : altSeq A B x (2 * (k : ℤ)) = altSeq A B x 0 := by
        have r1 := altSeq_reflect_fwd A B x (n₀ + (k : ℤ)) hk_spec.2 ((k : ℤ) - n₀ - 1)
        have r2 := altSeq_reflect_fwd A B x n₀ hn₀ (n₀ - 0)
        have ha : n₀ + (k : ℤ) + 1 + ((k : ℤ) - n₀ - 1) = 2 * (k : ℤ) := by ring
        have hb : n₀ + (k : ℤ) - ((k : ℤ) - n₀ - 1) = n₀ + 1 + (n₀ - 0) := by ring
        have hc : n₀ - (n₀ - 0) = 0 := by ring
        rw [ha, hb] at r1
        rw [hc] at r2
        exact r1.trans r2
      have hx : ((A.σ * B.σ) ^ k) x = x := by
        have h := altSeq_even_diff_pow A B x (i := 0) (j := 2 * (k : ℤ)) (by omega) h2k.symm
        have hdiv : (2 * (k : ℤ) - 0) / 2 = (k : ℤ) := by omega
        rw [hdiv, zpow_natCast] at h
        exact h
      exact hnone k hk_spec.1 hk8 hx
    · -- k ≥ 9: z i := altSeq A B x (n₀ + 1 + i) is injective!
      let z : Fin 9 → ℤ := fun i => altSeq A B x (n₀ + 1 + (i.val : ℤ))
      have hinj : Function.Injective z := by
        have hlt_ne : ∀ i j : Fin 9, i < j → z i ≠ z j := by
          intro i j hlt hij
          by_cases hpar : ((n₀ + 1 + (i.val : ℤ)) + (n₀ + 1 + (j.val : ℤ))) % 2 = 0
          · have hpow := altSeq_even_diff_pow A B x hpar hij
            have hr1 : 1 ≤ ((n₀ + 1 + (j.val : ℤ)) - (n₀ + 1 + (i.val : ℤ))) / 2 := by omega
            have hr8 : ((n₀ + 1 + (j.val : ℤ)) - (n₀ + 1 + (i.val : ℤ))) / 2 ≤ 8 := by omega
            exact hne_zpow _ hr1 hr8 hpow
          · obtain ⟨m, hm1, hm2, hmb⟩ := altSeq_midpoint A B x (by omega : n₀ + 1 + (i.val : ℤ) < n₀ + 1 + (j.val : ℤ)) hpar hij
            set t : ℕ := (m - n₀).toNat
            have ht : m = n₀ + (t : ℤ) := by omega
            rw [ht] at hmb
            exact hk_min t (by omega) (by omega) hmb
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hlt
        · exact absurd hij (hlt_ne i j hlt)
        · rfl
        · exact absurd hij.symm (hlt_ne j i hlt)
      exact no_alt_chain8 hfin ((n₀ + 1) % 2 != 0) z hinj (by
        intro i
        dsimp [z]
        have h1 : n₀ + 1 + ((i.val : ℤ) + 1) = (n₀ + 1 + (i.val : ℤ)) + 1 := by ring
        rw [h1, altSeq_step_fwd]
        by_cases hp1 : (n₀ + 1) % 2 = 0 <;> by_cases hp2 : i.val % 2 = 0
        · have : (n₀ + 1 + (i.val : ℤ)) % 2 = 0 := by omega
          simp [hp1, hp2, this]
        · have : (n₀ + 1 + (i.val : ℤ)) % 2 ≠ 0 := by omega
          simp [hp1, hp2, this]
        · have : (n₀ + 1 + (i.val : ℤ)) % 2 ≠ 0 := by omega
          simp [hp1, hp2, this]
        · have : (n₀ + 1 + (i.val : ℤ)) % 2 = 0 := by omega
          have hne1 : ((n₀ + 1) % 2 != 0) = true := by simp [hp1]
          have hne2 : (i.val % 2 == 0) = false := by simp [hp2]
          simp [hne1, hne2, this])
  · -- No bounce anywhere: z i := altSeq A B x i is injective!
    push Not at hbounce
    let z : Fin 9 → ℤ := fun i => altSeq A B x (i.val : ℤ)
    have hinj : Function.Injective z := by
      have hlt_ne : ∀ i j : Fin 9, i < j → z i ≠ z j := by
        intro i j hlt hij
        by_cases hpar : ((i.val : ℤ) + (j.val : ℤ)) % 2 = 0
        · have hpow := altSeq_even_diff_pow A B x hpar hij
          exact hne_zpow _ (by omega) (by omega) hpow
        · obtain ⟨m, _, _, hmb⟩ := altSeq_midpoint A B x (by omega : (i.val : ℤ) < (j.val : ℤ)) hpar hij
          exact hbounce m hmb
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact absurd hij (hlt_ne i j hlt)
      · rfl
      · exact absurd hij.symm (hlt_ne j i hlt)
    exact no_alt_chain8 hfin false z hinj (by
      intro i
      dsimp [z]
      rw [altSeq_step_fwd]
      by_cases hp : i.val % 2 = 0
      · have : (i.val : ℤ) % 2 = 0 := by omega
        simp [hp, this]
      · have : (i.val : ℤ) % 2 ≠ 0 := by omega
        simp [hp, this])

theorem H1_proof : OMA.R_mo_113783_R1.H1 := by
  refine ⟨840, ?_⟩
  intro a b ha hb hfin
  obtain ⟨⟨A, rfl⟩⟩ := CTData.of_isCT ha
  obtain ⟨⟨B, rfl⟩⟩ := CTData.of_isCT hb
  have h840 : (A.σ * B.σ) ^ 840 = 1 := by
    ext x
    obtain ⟨d, hd1, hd8, hdx⟩ := orbit_le_8 A B hfin x
    have hd_dvd : d ∣ 840 := by interval_cases d <;> decide
    obtain ⟨q, hq⟩ := hd_dvd
    rw [hq, pow_mul]
    have hpow : ∀ n : ℕ, (((A.σ * B.σ) ^ d) ^ n) x = x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hdx]
    exact hpow q
  exact orderOf_le_of_pow_eq_one (by decide) h840

end OMA.P_mo_113783_R1_H1

theorem OMA.solution : OMA.R_mo_113783_R1.H1 := OMA.P_mo_113783_R1_H1.H1_proof
