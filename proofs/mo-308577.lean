import OMAStatements.S_mo_308577
import Mathlib.Tactic

namespace OMA.S_mo_308577

section W27gen

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

def w27g (s : Fin n → K) (x y : Fin n → K) : K := ∑ i, s i * (x i * y i)

def w27Q (s : Fin n → K) (x y : Fin n → K) : K :=
  w27g s x x * w27g s y y - w27g s x y * w27g s x y

lemma w27g_comm (s : Fin n → K) (x y : Fin n → K) : w27g s x y = w27g s y x := by
  unfold w27g; congr 1; ext i; ring

lemma w27g_add_left (s : Fin n → K) (x₁ x₂ y : Fin n → K) :
    w27g s (x₁ + x₂) y = w27g s x₁ y + w27g s x₂ y := by
  unfold w27g; rw [← Finset.sum_add_distrib]; congr 1; ext i; simp only [Pi.add_apply]; ring

lemma w27g_smul_left (s : Fin n → K) (c : K) (x y : Fin n → K) :
    w27g s (c • x) y = c * w27g s x y := by
  unfold w27g; rw [Finset.mul_sum]; congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma w27g_add_right (s : Fin n → K) (x y₁ y₂ : Fin n → K) :
    w27g s x (y₁ + y₂) = w27g s x y₁ + w27g s x y₂ := by
  rw [w27g_comm, w27g_add_left, w27g_comm s y₁, w27g_comm s y₂]

lemma w27g_smul_right (s : Fin n → K) (c : K) (x y : Fin n → K) :
    w27g s x (c • y) = c * w27g s x y := by
  rw [w27g_comm, w27g_smul_left, w27g_comm s y]

structure W27ACT (D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K) : Prop where
  add1 : ∀ x₁ x₂ y z w, D (x₁ + x₂) y z w = D x₁ y z w + D x₂ y z w
  smul1 : ∀ (c : K) x y z w, D (c • x) y z w = c * D x y z w
  skew : ∀ x y z w, D x y z w = - D y x z w
  psym : ∀ x y z w, D x y z w = D z w x y
  bianchi : ∀ x y z w, D x y z w + D y z x w + D z x y w = 0

namespace W27ACT

variable {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K} (h : W27ACT D)
include h

lemma add2 (x y₁ y₂ z w : Fin n → K) : D x (y₁ + y₂) z w = D x y₁ z w + D x y₂ z w := by
  rw [h.skew, h.add1, h.skew y₁, h.skew y₂]; ring

lemma smul2 (c : K) (x y z w : Fin n → K) : D x (c • y) z w = c * D x y z w := by
  rw [h.skew, h.smul1, h.skew y]; ring

lemma add3 (x y z₁ z₂ w : Fin n → K) : D x y (z₁ + z₂) w = D x y z₁ w + D x y z₂ w := by
  rw [h.psym, h.add1, h.psym z₁, h.psym z₂]

lemma smul3 (c : K) (x y z w : Fin n → K) : D x y (c • z) w = c * D x y z w := by
  rw [h.psym, h.smul1, h.psym z]

lemma add4 (x y z w₁ w₂ : Fin n → K) : D x y z (w₁ + w₂) = D x y z w₁ + D x y z w₂ := by
  rw [h.psym, h.add2, h.psym _ _ x, h.psym _ _ x]

lemma smul4 (c : K) (x y z w : Fin n → K) : D x y z (c • w) = c * D x y z w := by
  rw [h.psym, h.smul2, h.psym _ _ x]

lemma skew34 (x y z w : Fin n → K) : D x y z w = - D x y w z := by
  rw [h.psym, h.skew, h.psym w]

lemma self12 (x z w : Fin n → K) : D x x z w = 0 := by
  have := h.skew x x z w; linarith

lemma self34 (x y z : Fin n → K) : D x y z z = 0 := by
  have := h.skew34 x y z z; linarith

lemma swap2 (x y : Fin n → K) : D x y x y = D y x y x := by
  rw [h.skew, h.skew34]; ring

end W27ACT

def W27FN (s : Fin n → K) (D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K) :
    Prop :=
  ∀ u v, w27g s u u = 0 → w27g s u v = 0 → w27g s v v ≠ 0 → D u v u v = 0

lemma w27_lemA {s : Fin n → K} {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D) (x y z : Fin n → K) (hxy : w27g s x y = 0)
    (hxz : w27g s x z = 0) (hyz : w27g s y z = 0) (hxx : w27g s x x = - w27g s y y)
    (hzz : w27g s z z ≠ 0) : D x z y z = 0 ∧ D x z x z + D y z y z = 0 := by
  have hyx : w27g s y x = 0 := by rw [w27g_comm]; exact hxy
  have h1 := hN (x + y) z (by
      simp only [w27g_add_left, w27g_add_right]; linarith)
    (by simp only [w27g_add_left]; linarith) hzz
  have h2 := hN (x + (-1 : K) • y) z (by
      simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right]; linarith)
    (by simp only [w27g_add_left, w27g_smul_left]; linarith) hzz
  simp only [hD.add1, hD.add3, hD.smul1, hD.smul3] at h1 h2
  have h3 := hD.psym y z x z
  constructor
  · linear_combination (h1 - h2) / 4 - h3 / 2
  · linear_combination (h1 + h2) / 2

lemma w27_lemB0 {s : Fin n → K} {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D) (u z w : Fin n → K) (huu : w27g s u u = 0)
    (huz : w27g s u z = 0) (huw : w27g s u w = 0) (hzw : w27g s z w = 0)
    (hzz : w27g s z z ≠ 0) (hww : w27g s w w ≠ 0) : D u z u w = 0 := by
  have hz0 := hN u z huu huz hzz
  have hw0 := hN u w huu huw hww
  have hwz : w27g s w z = 0 := by rw [w27g_comm]; exact hzw
  have key : ∀ l : K, l ≠ 0 → w27g s z z + l * l * w27g s w w ≠ 0 → D u z u w = 0 := by
    intro l hl hne
    have h1 := hN u (z + l • w) huu (by
        simp only [w27g_add_right, w27g_smul_right]; rw [huz, huw]; ring)
      (by simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right]
          rw [hzw, hwz]; convert hne using 1; ring)
    simp only [hD.add2, hD.add4, hD.smul2, hD.smul4] at h1
    have h3 := hD.psym u w u z
    have h4 : (2 * l) * D u z u w = 0 := by
      linear_combination h1 - hz0 - l * l * hw0 - l * h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exfalso; apply hl; linarith
    · exact h5
  by_cases hc : w27g s z z + 1 * 1 * w27g s w w ≠ 0
  · exact key 1 one_ne_zero hc
  · push_neg at hc
    apply key 2 two_ne_zero
    intro h6
    apply hww
    linarith

lemma w27_lemB {s : Fin n → K} {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D) (x y z w : Fin n → K) (hxy : w27g s x y = 0)
    (hxz : w27g s x z = 0) (hyz : w27g s y z = 0) (hxw : w27g s x w = 0)
    (hyw : w27g s y w = 0) (hzw : w27g s z w = 0) (hxx : w27g s x x = - w27g s y y)
    (hzz : w27g s z z ≠ 0) (hww : w27g s w w ≠ 0) : D x z y w + D y z x w = 0 := by
  have hyx : w27g s y x = 0 := by rw [w27g_comm]; exact hxy
  have h1 := w27_lemB0 hD hN (x + y) z w (by
      simp only [w27g_add_left, w27g_add_right]; linarith)
    (by simp only [w27g_add_left]; linarith) (by simp only [w27g_add_left]; linarith) hzw hzz hww
  have h2 := w27_lemB0 hD hN (x + (-1 : K) • y) z w (by
      simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right]; linarith)
    (by simp only [w27g_add_left, w27g_smul_left]; linarith)
    (by simp only [w27g_add_left, w27g_smul_left]; linarith) hzw hzz hww
  simp only [hD.add1, hD.add3, hD.smul1, hD.smul3] at h1 h2
  linear_combination (h1 - h2) / 2

def W27Frame (s : Fin n → K) (μ : K) (f : Fin n → Fin n → K) : Prop :=
  ∀ a b, w27g s (f a) (f b) = if a = b then μ * s a else 0

def w27rot (f : Fin n → Fin n → K) (i j : Fin n) : Fin n → Fin n → K := fun a =>
  if a = i then (3 : K) • f i + (4 : K) • f j
  else if a = j then (-4 : K) • f i + (3 : K) • f j else (5 : K) • f a

lemma w27rot_frame {s : Fin n → K} {μ : K} {f : Fin n → Fin n → K} (hf : W27Frame s μ f)
    {i j : Fin n} (hij : i ≠ j) (hs : s i = s j) : W27Frame s (25 * μ) (w27rot f i j) := by
  have hji : j ≠ i := Ne.symm hij
  have ri : w27rot f i j i = (3 : K) • f i + (4 : K) • f j := by simp [w27rot]
  have rj : w27rot f i j j = (-4 : K) • f i + (3 : K) • f j := by simp [w27rot, hji]
  have ro : ∀ a, a ≠ i → a ≠ j → w27rot f i j a = (5 : K) • f a := by
    intro a h1 h2; simp [w27rot, h1, h2]
  have gii := hf i i
  have gjj := hf j j
  have gij := hf i j
  have gji := hf j i
  simp only [if_true, hij, hji, if_false] at gii gjj gij gji
  have cls : ∀ a, a = i ∨ a = j ∨ (a ≠ i ∧ a ≠ j) := by
    intro a
    by_cases h1 : a = i
    · exact Or.inl h1
    by_cases h2 : a = j
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  intro a b
  rcases cls a with ha | ha | ⟨ha1, ha2⟩ <;> rcases cls b with hb | hb | ⟨hb1, hb2⟩
  · rw [ha, hb, ri]
    simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right, gii, gjj, gij,
      gji, if_true]
    rw [hs]; ring
  · rw [ha, hb, ri, rj]
    simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right, gii, gjj, gij,
      gji, hij, if_false]
    rw [hs]; ring
  · rw [ha, ri, ro b hb1 hb2]
    simp only [w27g_add_left, w27g_smul_left, w27g_smul_right, hf i b, hf j b, Ne.symm hb1,
      Ne.symm hb2, if_false]
    ring
  · rw [ha, hb, ri, rj]
    simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right, gii, gjj, gij,
      gji, hji, if_false]
    rw [hs]; ring
  · rw [ha, hb, rj]
    simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right, gii, gjj, gij,
      gji, if_true]
    rw [hs]; ring
  · rw [ha, rj, ro b hb1 hb2]
    simp only [w27g_add_left, w27g_smul_left, w27g_smul_right, hf i b, hf j b, Ne.symm hb1,
      Ne.symm hb2, if_false]
    ring
  · rw [hb, ri, ro a ha1 ha2]
    simp only [w27g_add_right, w27g_smul_left, w27g_smul_right, hf a i, hf a j, ha1, ha2,
      if_false]
    ring
  · rw [hb, rj, ro a ha1 ha2]
    simp only [w27g_add_right, w27g_smul_left, w27g_smul_right, hf a i, hf a j, ha1, ha2,
      if_false]
    ring
  · rw [ro a ha1 ha2, ro b hb1 hb2]
    simp only [w27g_smul_left, w27g_smul_right, hf a b]
    split_ifs <;> ring

lemma w27_K1 {s : Fin n → K} {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hPos : ∃ i, s i = 1) (hNeg : ∃ j, s j = -1) {μ : K} (hμ : μ ≠ 0)
    {f : Fin n → Fin n → K} (hf : W27Frame s μ f)
    (a₀ b₀ : Fin n) (hab₀ : a₀ ≠ b₀) (h0 : D (f a₀) (f b₀) (f a₀) (f b₀) = 0) :
    ∀ a b, a ≠ b → D (f a) (f b) (f a) (f b) = 0 := by
  set Dp : Fin n → Fin n → K := fun a b => D (f a) (f b) (f a) (f b) with hDp
  have sym : ∀ a b, Dp a b = Dp b a := fun a b => hD.swap2 _ _
  have opp : ∀ a b, s a ≠ s b → s b = - s a := by
    intro a b hab
    rcases hs a with ha | ha <;> rcases hs b with hb | hb <;> simp_all
  have sne : ∀ c, s c ≠ 0 := by
    intro c; rcases hs c with h | h <;> rw [h] <;> norm_num
  have A2 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → s a ≠ s b → Dp a c + Dp b c = 0 := by
    intro a b c hab hac hbc hsab
    exact (w27_lemA hD hN (f a) (f b) (f c) (by rw [hf]; simp [hab]) (by rw [hf]; simp [hac])
      (by rw [hf]; simp [hbc]) (by rw [hf, hf]; simp [opp a b hsab])
      (by rw [hf]; simp [hμ, sne c])).2
  obtain ⟨i₀, j₀, hij₀, hs₀, hz₀⟩ : ∃ i₀ j₀, i₀ ≠ j₀ ∧ s i₀ ≠ s j₀ ∧ Dp i₀ j₀ = 0 := by
    by_cases hsab : s a₀ = s b₀
    · obtain ⟨m, hm⟩ : ∃ m, s m ≠ s a₀ := by
        rcases hs a₀ with h | h
        · obtain ⟨j, hj⟩ := hNeg; exact ⟨j, by rw [hj, h]; norm_num⟩
        · obtain ⟨i, hi⟩ := hPos; exact ⟨i, by rw [hi, h]; norm_num⟩
      have hma : m ≠ a₀ := fun h => hm (by rw [h])
      have hmb : m ≠ b₀ := fun h => hm (by rw [h, hsab])
      have e := A2 a₀ m b₀ (Ne.symm hma) hab₀ hmb (Ne.symm hm)
      refine ⟨m, b₀, hmb, by rw [← hsab]; exact hm, ?_⟩
      have h0' : Dp a₀ b₀ = 0 := h0
      linarith
    · exact ⟨a₀, b₀, hab₀, hsab, h0⟩
  have stepa : ∀ k, k ≠ i₀ → k ≠ j₀ → Dp i₀ k = 0 ∧ Dp j₀ k = 0 := by
    intro k hki hkj
    have e1 := A2 i₀ j₀ k hij₀ (Ne.symm hki) (Ne.symm hkj) hs₀
    by_cases hsk : s k = s i₀
    · have e2 := A2 k j₀ i₀ hkj hki (Ne.symm hij₀) (by rw [hsk]; exact hs₀)
      have e3 := sym j₀ i₀
      have e4 := sym k i₀
      constructor <;> linarith
    · have e2 := A2 k i₀ j₀ hki hkj hij₀ hsk
      have e3 := sym k j₀
      constructor <;> linarith
  have stepb : ∀ a b, a ≠ b → a ≠ i₀ → a ≠ j₀ → b ≠ i₀ → b ≠ j₀ → Dp a b = 0 := by
    intro a b hab hai haj hbi hbj
    by_cases hsa : s a = s i₀
    · have e := A2 a j₀ b haj hab (Ne.symm hbj) (by rw [hsa]; exact hs₀)
      have := (stepa b hbi hbj).2
      linarith
    · have e := A2 a i₀ b hai hab (Ne.symm hbi) hsa
      have := (stepa b hbi hbj).1
      linarith
  intro a b hab
  show Dp a b = 0
  by_cases hai : a = i₀
  · rw [hai]
    by_cases hbj : b = j₀
    · rw [hbj]; exact hz₀
    · exact (stepa b (fun h => hab (by rw [hai, h])) hbj).1
  · by_cases haj : a = j₀
    · rw [haj]
      by_cases hbi : b = i₀
      · rw [hbi, sym]; exact hz₀
      · exact (stepa b hbi (fun h => hab (by rw [haj, h]))).2
    · by_cases hbi : b = i₀
      · rw [hbi, sym]; exact (stepa a hai haj).1
      · by_cases hbj : b = j₀
        · rw [hbj, sym]; exact (stepa a hai haj).2
        · exact stepb a b hab hai haj hbi hbj

lemma w27_frame_aux {s : Fin n → K} (hs : ∀ i, s i = 1 ∨ s i = -1) {μ : K} (hμ : μ ≠ 0)
    {f : Fin n → Fin n → K} (hf : W27Frame s μ f) :
    (∀ a b, a ≠ b → w27g s (f a) (f b) = 0) ∧ (∀ a, w27g s (f a) (f a) ≠ 0) ∧
    (∀ a b, s a ≠ s b → w27g s (f a) (f a) = - w27g s (f b) (f b)) := by
  refine ⟨fun a b hab => by rw [hf]; simp [hab], fun a => ?_, fun a b hab => ?_⟩
  · rw [hf]; simp only [if_true]
    rcases hs a with h | h <;> rw [h] <;> simp [hμ]
  · rw [hf, hf]; simp only [if_true]
    rcases hs a with ha | ha <;> rcases hs b with hb | hb <;> rw [ha, hb] at hab ⊢ <;>
      first | (exfalso; exact hab rfl) | ring

lemma w27_K2 {s : Fin n → K} {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hPos : ∃ i, s i = 1) (hNeg : ∃ j, s j = -1) {μ : K} (hμ : μ ≠ 0)
    {f : Fin n → Fin n → K} (hf : W27Frame s μ f)
    (hall : ∀ a b, a ≠ b → D (f a) (f b) (f a) (f b) = 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → D (f a) (f b) (f c) (f b) = 0 := by
  intro a b c hab hbc hac
  obtain ⟨g0, gne, gopp⟩ := w27_frame_aux hs hμ hf
  by_cases hsac : s a = s c
  · have hf' := w27rot_frame hf hac hsac
    have ra : w27rot f a c a = (3 : K) • f a + (4 : K) • f c := by simp [w27rot]
    have rc : w27rot f a c c = (-4 : K) • f a + (3 : K) • f c := by simp [w27rot, Ne.symm hac]
    have rb : w27rot f a c b = (5 : K) • f b := by simp [w27rot, Ne.symm hab, hbc]
    have z1 := hall a c hac
    have z2 : D (f a) (f c) (f c) (f a) = 0 := by rw [hD.skew34]; simp [z1]
    have z3 : D (f c) (f a) (f a) (f c) = 0 := by rw [hD.skew]; simp [z1]
    have z4 : D (f c) (f a) (f c) (f a) = 0 := by rw [← hD.swap2]; exact z1
    have h0 : D (w27rot f a c a) (w27rot f a c c) (w27rot f a c a) (w27rot f a c c) = 0 := by
      rw [ra, rc]
      simp only [hD.add1, hD.add2, hD.add3, hD.add4, hD.smul1, hD.smul2, hD.smul3, hD.smul4,
        hD.self12, hD.self34, z1, z2, z3, z4]
      ring
    have h1 := w27_K1 hD hN hs hPos hNeg (mul_ne_zero (by norm_num) hμ) hf' a c hac h0 a b hab
    rw [ra, rb] at h1
    simp only [hD.add1, hD.add3, hD.smul1, hD.smul2, hD.smul3, hD.smul4] at h1
    have e1 := hD.psym (f c) (f b) (f a) (f b)
    have e2 := hall a b hab
    have e3 := hall c b (Ne.symm hbc)
    linarith
  · exact (w27_lemA hD hN (f a) (f c) (f b) (g0 a c hac) (g0 a b hab) (g0 c b (Ne.symm hbc))
      (gopp a c hsac) (gne b)).1

lemma w27_P {s : Fin n → K} {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hPos : ∃ i, s i = 1) (hNeg : ∃ j, s j = -1) {μ : K} (hμ : μ ≠ 0)
    {f : Fin n → Fin n → K} (hf : W27Frame s μ f)
    (hall : ∀ a b, a ≠ b → D (f a) (f b) (f a) (f b) = 0) :
    ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      D (f i) (f k) (f j) (f l) + D (f j) (f k) (f i) (f l) = 0 := by
  intro i j k l hij hik hil hjk hjl hkl
  obtain ⟨g0, gne, gopp⟩ := w27_frame_aux hs hμ hf
  by_cases hsij : s i = s j
  · have hf' := w27rot_frame hf hij hsij
    have ri : w27rot f i j i = (3 : K) • f i + (4 : K) • f j := by simp [w27rot]
    have rj : w27rot f i j j = (-4 : K) • f i + (3 : K) • f j := by simp [w27rot, Ne.symm hij]
    have rk : w27rot f i j k = (5 : K) • f k := by simp [w27rot, Ne.symm hik, Ne.symm hjk]
    have rl : w27rot f i j l = (5 : K) • f l := by simp [w27rot, Ne.symm hil, Ne.symm hjl]
    have z1 := hall i j hij
    have z2 : D (f i) (f j) (f j) (f i) = 0 := by rw [hD.skew34]; simp [z1]
    have z3 : D (f j) (f i) (f i) (f j) = 0 := by rw [hD.skew]; simp [z1]
    have z4 : D (f j) (f i) (f j) (f i) = 0 := by rw [← hD.swap2]; exact z1
    have h0 : D (w27rot f i j i) (w27rot f i j j) (w27rot f i j i) (w27rot f i j j) = 0 := by
      rw [ri, rj]
      simp only [hD.add1, hD.add2, hD.add3, hD.add4, hD.smul1, hD.smul2, hD.smul3, hD.smul4,
        hD.self12, hD.self34, z1, z2, z3, z4]
      ring
    have hall' := w27_K1 hD hN hs hPos hNeg (mul_ne_zero (by norm_num) hμ) hf' i j hij h0
    have h1 := w27_K2 hD hN hs hPos hNeg (mul_ne_zero (by norm_num) hμ) hf' hall' k i l
      (Ne.symm hik) hil hkl
    rw [ri, rk, rl] at h1
    simp only [hD.add2, hD.add4, hD.smul1, hD.smul2, hD.smul3, hD.smul4] at h1
    have e1 := w27_K2 hD hN hs hPos hNeg hμ hf hall k i l (Ne.symm hik) hil hkl
    have e2 := w27_K2 hD hN hs hPos hNeg hμ hf hall k j l (Ne.symm hjk) hjl hkl
    have e3 : D (f k) (f i) (f l) (f j) = D (f i) (f k) (f j) (f l) := by
      rw [hD.skew, hD.skew34 (f i)]; ring
    have e4 : D (f k) (f j) (f l) (f i) = D (f j) (f k) (f i) (f l) := by
      rw [hD.skew, hD.skew34 (f j)]; ring
    linarith
  · exact w27_lemB hD hN (f i) (f j) (f k) (f l) (g0 i j hij) (g0 i k hik) (g0 j k hjk)
      (g0 i l hil) (g0 j l hjl) (g0 k l hkl) (gopp i j hsij) (gne k) (gne l)

lemma w27_K3 {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) {f : Fin n → Fin n → K}
    (hP : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      D (f i) (f k) (f j) (f l) + D (f j) (f k) (f i) (f l) = 0) :
    ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      D (f a) (f b) (f c) (f d) = 0 := by
  intro a b c d hab hac had hbc hbd hcd
  have P1 := hP a b c d hab hac had hbc hbd hcd
  have P2 := hP b d a c hbd (Ne.symm hab) hbc (Ne.symm had) (Ne.symm hcd) hac
  have Bi := hD.bianchi (f a) (f b) (f c) (f d)
  have s1 := hD.psym (f b) (f c) (f a) (f d)
  have s2 := hD.skew (f c) (f a) (f b) (f d)
  have s3 : D (f b) (f a) (f d) (f c) = D (f a) (f b) (f c) (f d) := by
    rw [hD.skew, hD.skew34 (f a)]; ring
  have s4 := hD.skew (f d) (f a) (f b) (f c)
  linarith

lemma w27_comp {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) {f : Fin n → Fin n → K}
    (hall : ∀ a b, a ≠ b → D (f a) (f b) (f a) (f b) = 0)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → D (f a) (f b) (f c) (f b) = 0)
    (h3 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      D (f a) (f b) (f c) (f d) = 0) :
    ∀ a b c d, D (f a) (f b) (f c) (f d) = 0 := by
  intro a b c d
  by_cases hab : a = b
  · rw [hab]; exact hD.self12 _ _ _
  by_cases hcd : c = d
  · rw [hcd]; exact hD.self34 _ _ _
  by_cases hac : a = c
  · rw [← hac]
    by_cases hbd : b = d
    · rw [← hbd]; exact hall a b hab
    · rw [hD.skew, hD.skew34 (f b)]
      have := h2 b a d (Ne.symm hab) (by rw [hac]; exact hcd) hbd
      simp [this]
  by_cases had : a = d
  · rw [← had]
    by_cases hbc : b = c
    · rw [← hbc, hD.skew34]; simp [hall a b hab]
    · rw [hD.skew34, hD.skew, hD.skew34 (f b)]
      have := h2 b a c (Ne.symm hab) hac hbc
      simp [this]
  by_cases hbc : b = c
  · rw [← hbc, hD.skew, hD.skew34 (f b), hD.skew]
    have := h2 a b d hab (by rw [hbc]; exact hcd) had
    simp [this]
  by_cases hbd : b = d
  · rw [← hbd]; exact h2 a b c hab hbc hac
  exact h3 a b c d hab hac had hbc hbd hcd

lemma w27_std_frame (s : Fin n → K) : W27Frame s 1 (fun a => Pi.single a (1 : K)) := by
  intro a b
  unfold w27g
  by_cases hab : a = b
  · rw [hab]
    simp only [if_true, one_mul]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Pi.single_apply, hc]
    · simp
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hca : c = a
    · rw [hca]; simp [Pi.single_apply, hab]
    · simp [Pi.single_apply, hca]

lemma w27_expand1 (φ : (Fin n → K) → K) (hadd : ∀ u v, φ (u + v) = φ u + φ v)
    (hsmul : ∀ (c : K) u, φ (c • u) = c * φ u) (hb : ∀ a, φ (Pi.single a 1) = 0)
    (x : Fin n → K) : φ x = 0 := by
  have hx : x = ∑ a, x a • Pi.single a (1 : K) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  let ψ : (Fin n → K) →+ K := AddMonoidHom.mk' φ hadd
  have hsum : φ (∑ a, x a • Pi.single a (1 : K)) = ∑ a, φ (x a • Pi.single a (1 : K)) :=
    map_sum ψ _ _
  rw [hx, hsum]
  apply Finset.sum_eq_zero
  intro a _
  rw [hsmul, hb, mul_zero]

lemma w27_zero_of_basis {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D)
    (hb : ∀ a b c d, D (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1) = 0) :
    ∀ x y z w, D x y z w = 0 := by
  have h4 : ∀ a b c w, D (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) w = 0 :=
    fun a b c w => w27_expand1 _ (hD.add4 _ _ _) (fun c' u => hD.smul4 c' _ _ _ u) (hb a b c) w
  have h3 : ∀ a b z w, D (Pi.single a 1) (Pi.single b 1) z w = 0 :=
    fun a b z w => w27_expand1 (fun z => D (Pi.single a 1) (Pi.single b 1) z w)
      (fun u v => hD.add3 _ _ u v w) (fun c' u => hD.smul3 c' _ _ u w) (fun c => h4 a b c w) z
  have h2 : ∀ a y z w, D (Pi.single a 1) y z w = 0 :=
    fun a y z w => w27_expand1 (fun y => D (Pi.single a 1) y z w)
      (fun u v => hD.add2 _ u v z w) (fun c' u => hD.smul2 c' _ u z w) (fun b => h3 a b z w) y
  intro x y z w
  exact w27_expand1 (fun x => D x y z w) (fun u v => hD.add1 u v y z w)
    (fun c' u => hD.smul1 c' u y z w) (fun a => h2 a y z w) x

theorem w27_kulkarni (s : Fin n → K) (hs : ∀ i, s i = 1 ∨ s i = -1) (i₀ j₀ : Fin n)
    (hi₀ : s i₀ = 1) (hj₀ : s j₀ = -1)
    {D : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hD : W27ACT D) (hN : W27FN s D)
    (h0 : D (Pi.single i₀ 1) (Pi.single j₀ 1) (Pi.single i₀ 1) (Pi.single j₀ 1) = 0) :
    ∀ x y z w, D x y z w = 0 := by
  have hf := w27_std_frame (K := K) s
  have hij : i₀ ≠ j₀ := by
    intro h; rw [h] at hi₀; rw [hi₀] at hj₀; norm_num at hj₀
  have hall := w27_K1 hD hN hs ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ one_ne_zero hf i₀ j₀ hij h0
  have hK2 := w27_K2 hD hN hs ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ one_ne_zero hf hall
  have hP := w27_P hD hN hs ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ one_ne_zero hf hall
  have hK3 := w27_K3 hD hP
  exact w27_zero_of_basis hD (w27_comp hD hall hK2 hK3)

set_option maxHeartbeats 1000000 in
lemma w27quad (A B C D E : K) (hD : D ≠ 0)
    (h : ∀ t : K, D * t + E * t ^ 2 ≠ 0 → 0 ≤ (A + B * t + C * t ^ 2) / (D * t + E * t ^ 2)) :
    A = 0 := by
  by_contra hA
  have hApos : 0 < |A| := abs_pos.mpr hA
  have hDpos : 0 < |D| := abs_pos.mpr hD
  set M : K := max (|E| / |D|) (max (2 * |B| / |A|) (2 * |C| / |A|)) + 1 with hM_def
  have hMpos : 0 < M := by positivity
  set δ : K := min 1 (1 / (2 * M)) with hδ_def
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ ≤ 1 / (2 * M) := min_le_right _ _
  have hδ_lt_D : δ * |E| < |D| := by
    have h1 : |E| / |D| < M := by
      have : |E| / |D| ≤ max (|E| / |D|) (max (2 * |B| / |A|) (2 * |C| / |A|)) := le_max_left _ _
      linarith
    have h2 : δ * M ≤ 1 / 2 := by
      calc δ * M ≤ (1 / (2 * M)) * M := mul_le_mul_of_nonneg_right hδM (le_of_lt hMpos)
        _ = 1 / 2 := by field_simp
    have h3 : δ * (|E| / |D|) < 1 := by
      calc δ * (|E| / |D|) ≤ δ * M := mul_le_mul_of_nonneg_left (le_of_lt h1) (le_of_lt hδpos)
        _ ≤ 1 / 2 := h2
        _ < 1 := by norm_num
    have h4 := (mul_lt_mul_iff_left₀ hDpos).mpr h3
    calc δ * |E| = δ * (|E| / |D|) * |D| := by field_simp
      _ < 1 * |D| := h4
      _ = |D| := one_mul _
  have hδ_lt_A : δ * |B| + δ ^ 2 * |C| < |A| := by
    have hB : 2 * |B| / |A| < M := by
      have : 2 * |B| / |A| ≤ max (|E| / |D|) (max (2 * |B| / |A|) (2 * |C| / |A|)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hC : 2 * |C| / |A| < M := by
      have : 2 * |C| / |A| ≤ max (|E| / |D|) (max (2 * |B| / |A|) (2 * |C| / |A|)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have h2 : δ * M ≤ 1 / 2 := by
      calc δ * M ≤ (1 / (2 * M)) * M := mul_le_mul_of_nonneg_right hδM (le_of_lt hMpos)
        _ = 1 / 2 := by field_simp
    have hB2 : δ * |B| < |A| / 2 := by
      have : δ * (2 * |B| / |A|) < 1 := by
        calc δ * (2 * |B| / |A|) < δ * M := mul_lt_mul_of_pos_left hB hδpos
          _ ≤ 1 / 2 := h2
          _ < 1 := by norm_num
      have h4 := (mul_lt_mul_iff_left₀ hApos).mpr this
      have h5 : δ * (2 * |B| / |A|) * |A| = 2 * (δ * |B|) := by field_simp
      linarith
    have hC2 : δ ^ 2 * |C| < |A| / 2 := by
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have : δ * (2 * |C| / |A|) < 1 := by
        calc δ * (2 * |C| / |A|) < δ * M := mul_lt_mul_of_pos_left hC hδpos
          _ ≤ 1 / 2 := h2
          _ < 1 := by norm_num
      have h4 := (mul_lt_mul_iff_left₀ hApos).mpr this
      have h5 : δ * (2 * |C| / |A|) * |A| = 2 * (δ * |C|) := by field_simp
      have h6 : δ ^ 2 * |C| ≤ δ * |C| := mul_le_mul_of_nonneg_right hδ2 (abs_nonneg _)
      linarith
    linarith
  set t : K := if (0 < A ↔ 0 < D) then -δ else δ with ht_def
  have htabs : |t| = δ := by
    by_cases hc : 0 < A ↔ 0 < D
    · simp [ht_def, hc, abs_of_pos hδpos]
    · simp [ht_def, hc, abs_of_pos hδpos]
  have hADt : A * (D * t) < 0 := by
    by_cases hA0 : 0 < A <;> by_cases hD0 : 0 < D
    · have : t = -δ := by simp [ht_def, hA0, hD0]
      rw [this]; have := mul_pos hA0 hD0; nlinarith
    · have hDneg : D < 0 := lt_of_le_of_ne (not_lt.mp hD0) hD
      have : t = δ := by simp [ht_def, hA0, hD0]
      rw [this]; have := mul_neg_of_pos_of_neg hA0 hDneg; nlinarith
    · have hAneg : A < 0 := lt_of_le_of_ne (not_lt.mp hA0) hA
      have : t = δ := by simp [ht_def, hA0, hD0]
      rw [this]; have := mul_neg_of_neg_of_pos hAneg hD0; nlinarith
    · have hAneg : A < 0 := lt_of_le_of_ne (not_lt.mp hA0) hA
      have hDneg : D < 0 := lt_of_le_of_ne (not_lt.mp hD0) hD
      have : t = -δ := by simp [ht_def, hA0, hD0]
      rw [this]; have := mul_pos_of_neg_of_neg hAneg hDneg; nlinarith
  have hQne : D * t + E * t ^ 2 ≠ 0 := by
    intro h0
    have h1 : |D * t| = |E * t ^ 2| := by
      have : D * t = -(E * t ^ 2) := by linarith
      rw [this, abs_neg]
    rw [abs_mul, abs_mul, abs_pow, htabs] at h1
    have h2 : |D| * δ = |E| * δ ^ 2 := h1
    have h3 : |D| = δ * |E| := by nlinarith
    linarith
  have hnonneg := h t hQne
  have hnum_sign : 0 < A * (A + B * t + C * t ^ 2) := by
    have h1 : |B * t + C * t ^ 2| ≤ δ * |B| + δ ^ 2 * |C| := by
      calc |B * t + C * t ^ 2| ≤ |B * t| + |C * t ^ 2| := abs_add_le _ _
        _ = |B| * |t| + |C| * |t| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
        _ = δ * |B| + δ ^ 2 * |C| := by rw [htabs]; ring
    have h2 : |B * t + C * t ^ 2| < |A| := lt_of_le_of_lt h1 hδ_lt_A
    have h3 : -(A * (B * t + C * t ^ 2)) ≤ |A| * |B * t + C * t ^ 2| := by
      calc -(A * (B * t + C * t ^ 2)) ≤ |A * (B * t + C * t ^ 2)| := neg_le_abs _
        _ = |A| * |B * t + C * t ^ 2| := abs_mul _ _
    have h4 : |A| * |B * t + C * t ^ 2| < |A| * |A| := mul_lt_mul_of_pos_left h2 hApos
    have h5 : |A| * |A| = A * A := by rw [← sq, sq_abs, sq]
    nlinarith
  have hden_sign : 0 < (D * t) * (D * t + E * t ^ 2) := by
    have h1 : |E * t ^ 2| = δ ^ 2 * |E| := by rw [abs_mul, abs_pow, htabs]; ring
    have h2 : |D * t| = δ * |D| := by rw [abs_mul, htabs]; ring
    have h3 : |E * t ^ 2| < |D * t| := by
      rw [h1, h2]
      nlinarith
    have h4 : -((D * t) * (E * t ^ 2)) ≤ |D * t| * |E * t ^ 2| := by
      calc -((D * t) * (E * t ^ 2)) ≤ |(D * t) * (E * t ^ 2)| := neg_le_abs _
        _ = |D * t| * |E * t ^ 2| := abs_mul _ _
    have h5 : |D * t| * |E * t ^ 2| < |D * t| * |D * t| :=
      mul_lt_mul_of_pos_left h3 (by rw [h2]; positivity)
    have h6 : |D * t| * |D * t| = (D * t) * (D * t) := by rw [← sq, sq_abs, sq]
    nlinarith
  have hprod : (A + B * t + C * t ^ 2) * (D * t + E * t ^ 2) < 0 := by
    have h1 : (A * (D * t)) * ((A + B * t + C * t ^ 2) * (D * t + E * t ^ 2)) =
        (A * (A + B * t + C * t ^ 2)) * ((D * t) * (D * t + E * t ^ 2)) := by ring
    have h2 : 0 < (A * (A + B * t + C * t ^ 2)) * ((D * t) * (D * t + E * t ^ 2)) :=
      mul_pos hnum_sign hden_sign
    nlinarith
  have hsq : 0 < (D * t + E * t ^ 2) ^ 2 := sq_pos_of_ne_zero hQne
  have h1 : (A + B * t + C * t ^ 2) / (D * t + E * t ^ 2) * (D * t + E * t ^ 2) ^ 2 =
      (A + B * t + C * t ^ 2) * (D * t + E * t ^ 2) := by
    have key : ∀ X Y : K, Y ≠ 0 → X / Y * Y ^ 2 = X * Y := by
      intro X Y hY; rw [pow_two, ← mul_assoc, div_mul_cancel₀ X hY]
    exact key _ _ hQne
  nlinarith


lemma w27_single_right (s : Fin n → K) (x : Fin n → K) (a : Fin n) :
    w27g s x (Pi.single a 1) = s a * x a := by
  unfold w27g
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

def w27R1 (s : Fin n → K) (x y z w : Fin n → K) : K :=
  w27g s x z * w27g s y w - w27g s x w * w27g s y z

lemma w27R_ACT (B : (Fin n → K) → (Fin n → K) → K)
    (hadd : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hsmul : ∀ (c : K) x y, B (c • x) y = c * B x y) (hsymm : ∀ x y, B x y = B y x) :
    W27ACT (fun x y z w => B x z * B y w - B x w * B y z) where
  add1 x₁ x₂ y z w := by simp only [hadd]; ring
  smul1 c x y z w := by simp only [hsmul]; ring
  skew x y z w := by ring
  psym x y z w := by rw [hsymm z x, hsymm w y, hsymm z y, hsymm w x]; ring
  bianchi x y z w := by rw [hsymm y x, hsymm z x, hsymm z y]; ring

lemma W27ACT.comb {T R : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hT : W27ACT T) (hR : W27ACT R) (c : K) :
    W27ACT (fun x y z w => T x y z w - c * R x y z w) where
  add1 x₁ x₂ y z w := by simp only [hT.add1, hR.add1]; ring
  smul1 a x y z w := by simp only [hT.smul1, hR.smul1]; ring
  skew x y z w := by rw [hT.skew, hR.skew]; ring
  psym x y z w := by rw [hT.psym, hR.psym]
  bianchi x y z w := by
    have h1 := hT.bianchi x y z w
    have h2 := hR.bianchi x y z w
    linear_combination h1 - c * h2

lemma W27ACT.neg {T : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hT : W27ACT T) : W27ACT (fun x y z w => - T x y z w) where
  add1 x₁ x₂ y z w := by simp only [hT.add1]; ring
  smul1 a x y z w := by simp only [hT.smul1]; ring
  skew x y z w := by rw [hT.skew]
  psym x y z w := by rw [hT.psym]
  bianchi x y z w := by
    have h1 := hT.bianchi x y z w
    linear_combination -h1

theorem w27_part1g (s : Fin n → K) (hs : ∀ i, s i = 1 ∨ s i = -1) (i₀ j₀ : Fin n)
    (hi₀ : s i₀ = 1) (hj₀ : s j₀ = -1)
    {T : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hT : W27ACT T) (C : K) (hK : ∀ x y, w27Q s x y ≠ 0 → C ≤ T x y x y / w27Q s x y) :
    ∃ c, C ≤ c ∧ (∀ x y z w, T x y z w = c * w27R1 s x y z w) ∧
      (∀ x y, w27Q s x y ≠ 0 → T x y x y / w27Q s x y = c) := by
  have hR := w27R_ACT (w27g s) (w27g_add_left s) (w27g_smul_left s) (w27g_comm s)
  have hT0 : ∀ y z w, T 0 y z w = 0 := fun y z w => by
    have := hT.smul1 0 0 y z w; simpa using this
  have hN : W27FN s T := by
    intro u v huu huv hvv
    by_cases hu0 : u = 0
    · rw [hu0]; exact hT0 _ _ _
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hu0
    have huw : w27g s u (Pi.single a 1) = s a * u a := w27_single_right s u a
    have hsa : s a ≠ 0 := by rcases hs a with h | h <;> rw [h] <;> norm_num
    have hD : 2 * w27g s u (Pi.single a 1) * w27g s v v ≠ 0 := by
      rw [huw]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hsa ha)) hvv
    have hvu : w27g s v u = 0 := by rw [w27g_comm]; exact huv
    have hwu : w27g s (Pi.single a 1) u = w27g s u (Pi.single a 1) := w27g_comm s _ u
    have hvw : w27g s v (Pi.single a 1) = w27g s (Pi.single a 1) v := w27g_comm s v _
    apply w27quad (T u v u v)
      (2 * T u v (Pi.single a 1) v - C * (2 * w27g s u (Pi.single a 1) * w27g s v v))
      (T (Pi.single a 1) v (Pi.single a 1) v - C * (w27g s (Pi.single a 1) (Pi.single a 1) *
        w27g s v v - w27g s (Pi.single a 1) v * w27g s (Pi.single a 1) v))
      (2 * w27g s u (Pi.single a 1) * w27g s v v)
      (w27g s (Pi.single a 1) (Pi.single a 1) * w27g s v v -
        w27g s (Pi.single a 1) v * w27g s (Pi.single a 1) v) hD
    intro t ht
    have hQ : w27Q s (u + t • Pi.single a 1) v = 2 * w27g s u (Pi.single a 1) * w27g s v v * t +
        (w27g s (Pi.single a 1) (Pi.single a 1) * w27g s v v -
          w27g s (Pi.single a 1) v * w27g s (Pi.single a 1) v) * t ^ 2 := by
      unfold w27Q
      simp only [w27g_add_left, w27g_add_right, w27g_smul_left, w27g_smul_right, huu, huv, hwu,
        hvw, hvu]
      ring
    have hTx : T (u + t • Pi.single a 1) v (u + t • Pi.single a 1) v = T u v u v +
        2 * T u v (Pi.single a 1) v * t + T (Pi.single a 1) v (Pi.single a 1) v * t ^ 2 := by
      simp only [hT.add1, hT.add3, hT.smul1, hT.smul3]
      rw [hT.psym (Pi.single a 1) v u v]
      ring
    have hk := hK (u + t • Pi.single a 1) v (by rw [hQ]; exact ht)
    rw [hQ, hTx] at hk
    have e : T u v u v + (2 * T u v (Pi.single a 1) v - C * (2 * w27g s u (Pi.single a 1) *
        w27g s v v)) * t + (T (Pi.single a 1) v (Pi.single a 1) v - C *
        (w27g s (Pi.single a 1) (Pi.single a 1) * w27g s v v - w27g s (Pi.single a 1) v *
          w27g s (Pi.single a 1) v)) * t ^ 2 =
        (T u v u v + 2 * T u v (Pi.single a 1) v * t + T (Pi.single a 1) v (Pi.single a 1) v *
          t ^ 2) - C * (2 * w27g s u (Pi.single a 1) * w27g s v v * t +
        (w27g s (Pi.single a 1) (Pi.single a 1) * w27g s v v - w27g s (Pi.single a 1) v *
          w27g s (Pi.single a 1) v) * t ^ 2) := by ring
    rw [e, sub_div, mul_div_assoc, div_self ht, mul_one]
    linarith
  have hf := w27_std_frame (K := K) s
  have hij : i₀ ≠ j₀ := by
    intro h; rw [h] at hi₀; rw [hi₀] at hj₀; norm_num at hj₀
  have g00 : w27g s (Pi.single i₀ 1) (Pi.single i₀ 1) = 1 := by
    have := hf i₀ i₀; simp only [if_true] at this; rw [this, hi₀]; ring
  have g11 : w27g s (Pi.single j₀ 1) (Pi.single j₀ 1) = -1 := by
    have := hf j₀ j₀; simp only [if_true] at this; rw [this, hj₀]; ring
  have g01 : w27g s (Pi.single i₀ 1) (Pi.single j₀ 1) = 0 := by
    have := hf i₀ j₀; simp only [hij, if_false] at this; exact this
  have g10 : w27g s (Pi.single j₀ 1) (Pi.single i₀ 1) = 0 := by
    rw [w27g_comm]; exact g01
  set c := - T (Pi.single i₀ 1) (Pi.single j₀ 1) (Pi.single i₀ 1) (Pi.single j₀ 1) with hc
  have hDact := W27ACT.comb hT hR c
  have hDN : W27FN s (fun x y z w => T x y z w -
      c * (w27g s x z * w27g s y w - w27g s x w * w27g s y z)) := by
    intro u v huu huv hvv
    beta_reduce
    rw [hN u v huu huv hvv, huu, w27g_comm s v u, huv]; ring
  have hzero := w27_kulkarni s hs i₀ j₀ hi₀ hj₀ hDact hDN (by
    rw [g00, g11, g01, g10, hc]; ring)
  have hTc : ∀ x y z w, T x y z w = c * w27R1 s x y z w := by
    intro x y z w
    have := hzero x y z w
    unfold w27R1; linarith
  have hsec : ∀ x y, w27Q s x y ≠ 0 → T x y x y / w27Q s x y = c := by
    intro x y hxy
    rw [hTc]
    have : w27R1 s x y x y = w27Q s x y := by
      unfold w27R1 w27Q; rw [w27g_comm s y x]
    rw [this, mul_div_assoc, div_self hxy, mul_one]
  refine ⟨c, ?_, hTc, hsec⟩
  have hQ : w27Q s (Pi.single i₀ 1) (Pi.single j₀ 1) = -1 := by
    unfold w27Q; rw [g00, g11, g01]; ring
  have h1 := hK (Pi.single i₀ 1) (Pi.single j₀ 1) (by rw [hQ]; norm_num)
  rw [hsec _ _ (by rw [hQ]; norm_num)] at h1
  exact h1

end W27gen

section W27inst

variable {k : Type}

noncomputable def w27inv (F : OrderedField k) (a : k) : k :=
  @ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)

lemma w27_add_cancel (F : OrderedField k) (x y z : k) (h : F.add x y = F.add x z) : y = z := by
  have := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at this
  exact this

lemma w27_mul_zero (F : OrderedField k) (a : k) : F.mul a F.zero = F.zero := by
  apply w27_add_cancel F (F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]

noncomputable def w27Field (F : OrderedField k) : Field k where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  inv := w27inv F
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero a := by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  nsmul := fun m a => @nsmulRec k ⟨F.zero⟩ ⟨F.add⟩ m a
  zsmul := fun m a => @zsmulRec k ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec k ⟨F.zero⟩ ⟨F.add⟩) m a
  neg_add_cancel := F.add_left_neg
  add_comm := F.add_comm
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one a := by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  zero_mul a := by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact w27_mul_zero F a
  mul_zero a := w27_mul_zero F a
  left_distrib := F.left_distrib
  right_distrib a b c := by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  mul_comm := F.mul_comm
  exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
  mul_inv_cancel a ha := by
    show F.mul a (w27inv F a) = F.one
    unfold w27inv; rw [if_neg (show ¬ (a = F.zero) from ha)]; exact F.mul_inv_cancel a ha
  inv_zero := by
    show w27inv F F.zero = F.zero
    unfold w27inv; rw [if_pos rfl]
  nnqsmul := _
  qsmul := _

noncomputable def w27LO (F : OrderedField k) : LinearOrder k where
  le := F.le
  lt := F.lt
  le_refl := F.le_refl
  le_trans := F.le_trans
  le_antisymm := F.le_antisymm
  le_total := F.le_total
  lt_iff_le_not_ge := F.lt_iff_le_not_le
  toDecidableLE := Classical.decRel _

lemma w27SOR (F : OrderedField k) :
    letI := w27Field F; letI := w27LO F; IsStrictOrderedRing k := by
  letI := w27Field F
  letI := w27LO F
  have hal : ∀ a b : k, a ≤ b → ∀ c, a + c ≤ b + c := fun a b h c => by
    show F.le (F.add a c) (F.add b c)
    rw [F.add_comm a c, F.add_comm b c]; exact F.add_le_add_left a b c h
  haveI : IsOrderedAddMonoid k := { add_le_add_left := hal }
  haveI : ZeroLEOneClass k := ⟨((F.lt_iff_le_not_le _ _).1 F.zero_lt_one).1⟩
  exact IsStrictOrderedRing.of_mul_pos (fun a b ha hb => F.mul_pos a b ha hb)

lemma w27_hinv (F : OrderedField k) (a : k) (ha : a ≠ F.zero) : F.inv a = w27inv F a := by
  unfold w27inv; rw [if_neg ha]

lemma w27_finSum (F : OrderedField k) [AddCommMonoid k] (hadd : ∀ a b, F.add a b = a + b)
    (hzero : F.zero = 0) : ∀ {m : ℕ} (f : Fin m → k), finSum F f = ∑ i, f i
  | 0, f => by simp [finSum, hzero]
  | m + 1, f => by
    rw [finSum, hadd, w27_finSum F hadd hzero, Fin.sum_univ_castSucc]
    rfl

variable [Field k] [LinearOrder k] [IsStrictOrderedRing k]

lemma w27_bridge (F : OrderedField k) (hadd : ∀ a b, F.add a b = a + b)
    (hmul : ∀ a b, F.mul a b = a * b) (hneg : ∀ a, F.neg a = -a) (hzero : F.zero = 0)
    (hone : F.one = 1) (hinv : ∀ a, a ≠ 0 → F.inv a = a⁻¹) (p q : ℕ) :
    (∀ x y, semiInner F p q x y = w27g (sigSign F p q) x y) ∧
    (∀ x y, gramDet F p q x y = w27Q (sigSign F p q) x y) ∧
    (∀ i, sigSign F p q i = 1 ∨ sigSign F p q i = -1) ∧
    (∀ (T : AlgCurvTensor F (p + q)) x y, gramDet F p q x y ≠ 0 →
      secCurv F T x y = T.R x y x y / gramDet F p q x y) ∧
    (∀ (T : AlgCurvTensor F (p + q)) c, HasConstSecCurv F p q T c ↔
      ∀ x y z w, T.R x y z w = c * w27R1 (sigSign F p q) x y z w) := by
  have hI : ∀ x y, semiInner F p q x y = w27g (sigSign F p q) x y := by
    intro x y
    unfold semiInner w27g
    rw [w27_finSum F hadd hzero]
    simp only [hmul]
  refine ⟨hI, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold gramDet w27Q
    simp only [hadd, hmul, hneg, hI]
    ring
  · intro i
    unfold sigSign
    split_ifs
    · left; exact hone
    · right; rw [hneg, hone]
  · intro T x y h
    unfold secCurv
    rw [hmul, hinv _ h, div_eq_mul_inv]
  · intro T c
    unfold HasConstSecCurv constCurvTensor w27R1
    simp only [hadd, hmul, hneg, hI, sub_eq_add_neg]

lemma w27_ACT_of (F : OrderedField k) (hadd : ∀ a b, F.add a b = a + b)
    (hmul : ∀ a b, F.mul a b = a * b) (hneg : ∀ a, F.neg a = -a) (hzero : F.zero = 0)
    {m : ℕ} (T : AlgCurvTensor F m) : W27ACT T.R where
  add1 x₁ x₂ y z w := by
    have h := T.add_left x₁ x₂ y z w
    have hv : vecAdd F x₁ x₂ = x₁ + x₂ := by funext i; exact hadd _ _
    rw [hv, hadd] at h; exact h
  smul1 c x y z w := by
    have h := T.smul_left c x y z w
    have hv : vecSmul F c x = c • x := by funext i; exact hmul _ _
    rw [hv, hmul] at h; exact h
  skew x y z w := by rw [T.skew_left, hneg]
  psym x y z w := T.pair_symm x y z w
  bianchi x y z w := by
    have h := T.bianchi x y z w
    rw [hadd, hadd, hzero] at h; exact h

def w27mk (F : OrderedField k) (hadd : ∀ a b, F.add a b = a + b)
    (hmul : ∀ a b, F.mul a b = a * b) (hneg : ∀ a, F.neg a = -a) (hzero : F.zero = 0)
    {m : ℕ} (R : (Fin m → k) → (Fin m → k) → (Fin m → k) → (Fin m → k) → k) (hR : W27ACT R) :
    AlgCurvTensor F m where
  R := R
  add_left x₁ x₂ y z w := by
    have hv : vecAdd F x₁ x₂ = x₁ + x₂ := by funext i; exact hadd _ _
    rw [hv, hadd]; exact hR.add1 x₁ x₂ y z w
  smul_left c x y z w := by
    have hv : vecSmul F c x = c • x := by funext i; exact hmul _ _
    rw [hv, hmul]; exact hR.smul1 c x y z w
  skew_left x y z w := by rw [hneg]; exact hR.skew x y z w
  pair_symm x y z w := hR.psym x y z w
  bianchi x y z w := by rw [hadd, hadd, hzero]; exact hR.bianchi x y z w

end W27inst

theorem w27_stmt12 (k : Type) (F : OrderedField k) (p q : Nat) (hp : p ≥ 1) (hq : q ≥ 1)
    (T : AlgCurvTensor F (p + q)) :
    (∀ C : k, (∀ x y, gramDet F p q x y ≠ F.zero → F.le C (secCurv F T x y)) →
        ∃ c : k, F.le C c ∧ HasConstSecCurv F p q T c) ∧
    (∀ C : k, (∀ x y, gramDet F p q x y ≠ F.zero → F.le (secCurv F T x y) C) →
        ∃ c : k, F.le c C ∧ HasConstSecCurv F p q T c) ∧
    ((∀ x y, gramDet F p q x y ≠ F.zero → F.lt F.zero (secCurv F T x y)) →
          ∃ c : k, F.lt F.zero c ∧ HasConstSecCurv F p q T c) := by
  letI : Field k := w27Field F
  letI : LinearOrder k := w27LO F
  haveI : IsStrictOrderedRing k := w27SOR F
  obtain ⟨hI, hG, hS, hSec, hH⟩ := w27_bridge F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    rfl rfl (fun a ha => w27_hinv F a ha) p q
  have hT := w27_ACT_of F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl T
  have hs0 : sigSign F p q ⟨0, by omega⟩ = 1 := by
    show (if (0 : ℕ) < p then F.one else F.neg F.one) = 1
    rw [if_pos (by omega)]; rfl
  have hs1 : sigSign F p q ⟨p, by omega⟩ = -1 := by
    show (if p < p then F.one else F.neg F.one) = -1
    rw [if_neg (by omega)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro C hK
    obtain ⟨c, hc, hTc, -⟩ := w27_part1g (sigSign F p q) hS ⟨0, by omega⟩ ⟨p, by omega⟩ hs0 hs1
      hT C (fun x y hxy => by
        have h1 := hK x y (by rw [hG]; exact hxy)
        rw [hSec T x y (by rw [hG]; exact hxy), hG] at h1
        exact h1)
    exact ⟨c, hc, (hH T c).2 hTc⟩
  · intro C hK
    obtain ⟨c, hc, hTc, -⟩ := w27_part1g (sigSign F p q) hS ⟨0, by omega⟩ ⟨p, by omega⟩ hs0 hs1
      hT.neg (-C) (fun x y hxy => by
        have h1 := hK x y (by rw [hG]; exact hxy)
        rw [hSec T x y (by rw [hG]; exact hxy), hG] at h1
        have h2 : T.R x y x y / w27Q (sigSign F p q) x y ≤ C := h1
        rw [neg_div]
        linarith)
    refine ⟨-c, by show -c ≤ C; linarith, (hH T (-c)).2 fun x y z w => ?_⟩
    have := hTc x y z w
    linarith
  · intro hK
    obtain ⟨c, hc, hTc, hsec⟩ := w27_part1g (sigSign F p q) hS ⟨0, by omega⟩ ⟨p, by omega⟩ hs0
      hs1 hT 0 (fun x y hxy => by
        have h1 := hK x y (by rw [hG]; exact hxy)
        rw [hSec T x y (by rw [hG]; exact hxy), hG] at h1
        exact le_of_lt h1)
    refine ⟨c, ?_, (hH T c).2 hTc⟩
    have hQ : w27Q (sigSign F p q) (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨p, by omega⟩ 1) ≠ 0 := by
      have hf := w27_std_frame (K := k) (sigSign F p q)
      have hne : (⟨0, by omega⟩ : Fin (p + q)) ≠ ⟨p, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      unfold w27Q
      rw [hf, hf, hf]
      simp only [if_true, hne, if_false, hs0, hs1]
      norm_num
    have h1 := hK (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨p, by omega⟩ 1) (by rw [hG]; exact hQ)
    rw [hSec T _ _ (by rw [hG]; exact hQ), hG, hsec _ _ hQ] at h1
    exact h1

theorem w27_stmt4 (k : Type) (F : OrderedField k) :
    ∃ T : AlgCurvTensor F (2 + 1),
      (∀ x y, F.lt F.zero (gramDet F 2 1 x y) → F.le F.zero (secCurv F T x y)) ∧
      (∀ x y, F.lt (gramDet F 2 1 x y) F.zero → F.le (secCurv F T x y) F.zero) ∧
      (∀ c : k, ¬ HasConstSecCurv F 2 1 T c) ∧
      (∀ M : k,
        (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt M (secCurv F T x y)) ∧
        (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt (secCurv F T x y) M)) := by
  letI : Field k := w27Field F
  letI : LinearOrder k := w27LO F
  haveI : IsStrictOrderedRing k := w27SOR F
  obtain ⟨hI, hG, hS, hSec, hH⟩ := w27_bridge F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    rfl rfl (fun a ha => w27_hinv F a ha) 2 1
  have hone : F.one = (1 : k) := rfl
  have hneg1 : F.neg F.one = (-1 : k) := rfl
  have hneg1' : F.neg (1 : k) = (-1 : k) := rfl
  have hs3 : ∀ x y : Fin (2 + 1) → k,
      w27g (sigSign F 2 1) x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := by
    intro x y
    unfold w27g sigSign
    simp [Fin.sum_univ_succ, hone, hneg1, hneg1']
    ring
  let P : (Fin (2 + 1) → k) → (Fin (2 + 1) → k) → k := fun x y => x 0 * y 0 + x 1 * y 1
  have hR := w27R_ACT P (fun x₁ x₂ y => by simp only [P, Pi.add_apply]; ring)
    (fun c x y => by simp only [P, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y => by simp only [P]; ring)
  let T := w27mk F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl _ hR
  have hTR : ∀ x y z w, T.R x y z w = P x z * P y w - P x w * P y z := fun _ _ _ _ => rfl
  have hnum : ∀ x y, T.R x y x y = (x 0 * y 1 - x 1 * y 0) ^ 2 := by
    intro x y; rw [hTR]; simp only [P]; ring
  have hQf : ∀ x y, w27Q (sigSign F 2 1) x y = (x 0 * x 0 + x 1 * x 1 - x 2 * x 2) *
      (y 0 * y 0 + y 1 * y 1 - y 2 * y 2) - (x 0 * y 0 + x 1 * y 1 - x 2 * y 2) ^ 2 := by
    intro x y; unfold w27Q; rw [hs3, hs3, hs3]; ring
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have hQ : (0 : k) < gramDet F 2 1 x y := h
    rw [hSec T x y hQ.ne', hnum]
    exact div_nonneg (sq_nonneg _) hQ.le
  · intro x y h
    have hQ : gramDet F 2 1 x y < 0 := h
    rw [hSec T x y hQ.ne, hnum]
    show (x 0 * y 1 - x 1 * y 0) ^ 2 / gramDet F 2 1 x y ≤ 0
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (inv_nonpos.2 hQ.le)
  · intro c hc
    rw [hH] at hc
    have h1 := hc ![1, 0, 0] ![0, 0, 1] ![1, 0, 0] ![0, 0, 1]
    have h2 := hc ![1, 0, 0] ![0, 1, 0] ![1, 0, 0] ![0, 1, 0]
    rw [hTR] at h1 h2
    simp only [w27R1, hs3, P] at h1 h2
    simp at h1 h2
    rw [h1] at h2
    norm_num at h2
  · intro M
    set N : k := 2 * |M| + 1 with hN
    have hN1 : (1 : k) ≤ N := by have := abs_nonneg M; linarith
    have hpos : (0 : k) < 2 * N + 1 := by linarith
    have hMle : M * (2 * N + 1) ≤ |M| * (2 * N + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) hpos.le
    have hMge : -(|M| * (2 * N + 1)) ≤ M * (2 * N + 1) := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le M) hpos.le
      linarith
    have habs := abs_nonneg M
    constructor
    · have hQv : gramDet F 2 1 ![1, 0, 0] ![0, N + 1, N] = 2 * N + 1 := by
        rw [hG, hQf]; simp; ring
      refine ⟨![1, 0, 0], ![0, N + 1, N], by rw [hQv]; exact hpos.ne', ?_⟩
      rw [hSec T _ _ (by rw [hQv]; exact hpos.ne'), hQv, hnum]
      show M < _
      rw [lt_div_iff₀ hpos]
      simp
      nlinarith
    · have hQv : gramDet F 2 1 ![1, 0, 0] ![0, N, N + 1] = -(2 * N + 1) := by
        rw [hG, hQf]; simp; ring
      have hneg : -(2 * N + 1) < (0 : k) := by linarith
      refine ⟨![1, 0, 0], ![0, N, N + 1], by rw [hQv]; exact hneg.ne, ?_⟩
      rw [hSec T _ _ (by rw [hQv]; exact hneg.ne), hQv, hnum]
      show _ < M
      rw [div_lt_iff_of_neg hneg]
      simp
      nlinarith

theorem w27_stmt5 (k : Type) (F : OrderedField k) :
    ∃ T : AlgCurvTensor F (3 + 0),
      (∀ x y, gramDet F 3 0 x y ≠ F.zero →
        F.le F.zero (secCurv F T x y) ∧ F.le (secCurv F T x y) F.one) ∧
      (∀ c : k, ¬ HasConstSecCurv F 3 0 T c) := by
  letI : Field k := w27Field F
  letI : LinearOrder k := w27LO F
  haveI : IsStrictOrderedRing k := w27SOR F
  obtain ⟨hI, hG, hS, hSec, hH⟩ := w27_bridge F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    rfl rfl (fun a ha => w27_hinv F a ha) 3 0
  have hone : F.one = (1 : k) := rfl
  have hneg1 : F.neg F.one = (-1 : k) := rfl
  have hs3 : ∀ x y : Fin (3 + 0) → k,
      w27g (sigSign F 3 0) x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    unfold w27g sigSign
    simp [Fin.sum_univ_succ, hone, hneg1]
    ring
  let P : (Fin (3 + 0) → k) → (Fin (3 + 0) → k) → k := fun x y => x 0 * y 0 + x 1 * y 1
  have hR := w27R_ACT P (fun x₁ x₂ y => by simp only [P, Pi.add_apply]; ring)
    (fun c x y => by simp only [P, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y => by simp only [P]; ring)
  let T := w27mk F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl _ hR
  have hTR : ∀ x y z w, T.R x y z w = P x z * P y w - P x w * P y z := fun _ _ _ _ => rfl
  have hnum : ∀ x y, T.R x y x y = (x 0 * y 1 - x 1 * y 0) ^ 2 := by
    intro x y; rw [hTR]; simp only [P]; ring
  have hQf : ∀ x y, w27Q (sigSign F 3 0) x y = (x 0 * y 1 - x 1 * y 0) ^ 2 +
      (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 := by
    intro x y; unfold w27Q; rw [hs3, hs3, hs3]; ring
  refine ⟨T, ?_, ?_⟩
  · intro x y h
    have h' : gramDet F 3 0 x y ≠ 0 := h
    have hQ : (0 : k) < gramDet F 3 0 x y := by
      rw [hG, hQf] at h' ⊢
      rcases lt_or_eq_of_le (show (0 : k) ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 +
        (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 by positivity) with h3 | h3
      · exact h3
      · exact absurd h3.symm h'
    rw [hSec T x y h', hnum]
    constructor
    · exact div_nonneg (sq_nonneg _) hQ.le
    · show (x 0 * y 1 - x 1 * y 0) ^ 2 / gramDet F 3 0 x y ≤ 1
      rw [div_le_one₀ hQ, hG, hQf]
      nlinarith [sq_nonneg (x 0 * y 2 - x 2 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  · intro c hc
    rw [hH] at hc
    have h1 := hc ![1, 0, 0] ![0, 0, 1] ![1, 0, 0] ![0, 0, 1]
    have h2 := hc ![1, 0, 0] ![0, 1, 0] ![1, 0, 0] ![0, 1, 0]
    rw [hTR] at h1 h2
    simp only [w27R1, hs3, P] at h1 h2
    simp at h1 h2
    rw [← h1] at h2
    norm_num at h2

def w27ratOF : OrderedField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha
  le_refl := le_refl
  le_trans := fun a b c => le_trans
  le_antisymm := fun a b => le_antisymm
  le_total := le_total
  lt_iff_le_not_le := fun a b => lt_iff_le_not_ge
  add_le_add_left := fun a b c h => add_le_add le_rfl h
  mul_pos := fun a b => mul_pos
  zero_lt_one := zero_lt_one

end OMA.S_mo_308577

theorem OMA.solution : type_of% @OMA.S_mo_308577.main := by
  refine ⟨fun k F p q hp hq _ T C hK => (OMA.S_mo_308577.w27_stmt12 k F p q hp hq T).1 C hK,
    fun k F p q hp hq _ T C hK => (OMA.S_mo_308577.w27_stmt12 k F p q hp hq T).2.1 C hK,
    fun k F p q hp hq _ T => ⟨(OMA.S_mo_308577.w27_stmt12 k F p q hp hq T).1 F.zero,
      (OMA.S_mo_308577.w27_stmt12 k F p q hp hq T).2.2⟩,
    OMA.S_mo_308577.w27_stmt4, ⟨OMA.S_mo_308577.w27_stmt5, ⟨OMA.S_mo_308577.w27ratOF⟩⟩⟩
