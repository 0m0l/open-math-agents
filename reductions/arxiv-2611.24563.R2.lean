import OMAStatements.S_arxiv_2611_24563

-- Reduction arxiv-2611.24563.R2 of Positivity and uniform log-concavity for rank-two Chern coefficients
-- Credit: @brennanmceachran
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2611_24563_R2
open OMA.S_arxiv_2611_24563 (newtonCoefficient)
-- F n a j r is the Schur (n-a-j,j) coefficient of
-- (n+a+r)! [z^(n+a+r)] exp(C) (T-z)^r L^a/r!, L'=zT', L(0)=0.
-- See Dong and Zhao, arXiv:2611.24563, (2.5), (2.11), (2.14).
-- This extension of their shifted array is inspired by @zainhash, note #2523469.
-- H1 identifies the combinatorial array with the original Newton coefficients.
-- H2 and H3 are adjacent minors involving two different rows of this array.
-- Neither inequality needs polynomials, alternating sums or division.
-- To verify H1, put U(a,r) = exp(C) (T-z)^r L^a/r! and V=T'.
-- The ODEs give 1/V = 1 - σz - ρL and
-- (U/V)' = -σU + (1-1/V)U(a,r-1) + az U(a-1,r).
-- Equating coefficients and applying Pieri gives the recurrence below.
-- On the a=0 boundary the two cross-minors squeeze the growth ratios.
-- The lemma two_rows proves a log-concavity margin equal to P(r)^2.
def H1 : Prop :=
  ∃ F : ℕ → ℤ → ℤ → ℤ → ℤ,
    ((∀ a j r : ℤ, F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) ∧
    (∀ (n : ℕ) (a j r : ℤ), F (n+1) a j r =
      if 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ)+1 ∧ 0 ≤ r ∧ a+r ≤ (n : ℤ)+1 then
        ((n : ℤ)+a+r) * (a * F n (a-1) j r +
          (F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1))) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1))
      else 0)) ∧
    ∀ k j : ℕ, 2*j ≤ k → ∀ N : ℕ,
      newtonCoefficient k j N = F k 0 j ((N : ℤ)-k) + F k 0 j ((N : ℤ)-k+1)

def H2 : Prop :=
  ∀ F : ℕ → ℤ → ℤ → ℤ → ℤ,
    ((∀ a j r : ℤ, F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) ∧
    (∀ (n : ℕ) (a j r : ℤ), F (n+1) a j r =
      if 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ)+1 ∧ 0 ≤ r ∧ a+r ≤ (n : ℤ)+1 then
        ((n : ℤ)+a+r) * (a * F n (a-1) j r +
          (F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1))) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1))
      else 0)) →
    ∀ (n : ℕ) (j : ℤ), 1 ≤ j → 2*j ≤ (n : ℤ)+1 →
    let P := fun r : ℤ => F n 0 j r + F n 0 j (r-1) + F n 0 (j-1) r + F n 0 (j-1) (r-1)
    let G := fun r : ℤ => F n 1 (j-1) r + F n 1 (j-1) (r-1)
    ∀ r : ℤ, 0 ≤ r → r ≤ n → P r * G (r+1) ≤ P (r+1) * G r

def H3 : Prop :=
  ∀ F : ℕ → ℤ → ℤ → ℤ → ℤ,
    ((∀ a j r : ℤ, F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) ∧
    (∀ (n : ℕ) (a j r : ℤ), F (n+1) a j r =
      if 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ)+1 ∧ 0 ≤ r ∧ a+r ≤ (n : ℤ)+1 then
        ((n : ℤ)+a+r) * (a * F n (a-1) j r +
          (F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1))) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1))
      else 0)) →
    ∀ (n : ℕ) (j : ℤ), 1 ≤ j → 2*j ≤ (n : ℤ)+1 →
    let P := fun r : ℤ => F n 0 j r + F n 0 j (r-1) + F n 0 (j-1) r + F n 0 (j-1) (r-1)
    let G := fun r : ℤ => F n 1 (j-1) r + F n 1 (j-1) (r-1)
    ∀ r : ℤ, 1 ≤ r → r ≤ n → P (r+1) * G (r-1) ≤ P r * G r

section
variable {F : ℕ → ℤ → ℤ → ℤ → ℤ}
variable (h : (∀ a j r : ℤ, F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) ∧
    (∀ (n : ℕ) (a j r : ℤ), F (n+1) a j r =
      if 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ)+1 ∧ 0 ≤ r ∧ a+r ≤ (n : ℤ)+1 then
        ((n : ℤ)+a+r) * (a * F n (a-1) j r +
          (F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1))) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1))
      else 0))
include h

lemma entries (n : ℕ) (a j r : ℤ) :
    0 ≤ F n a j r ∧
    (F n a j r ≠ 0 ↔ 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ) ∧
      0 ≤ r ∧ a+r ≤ n ∧ (n = 0 ∨ 0 < a ∨ 0 < j ∨ 0 < r)) := by
  induction n generalizing a j r with
  | zero =>
    rw [h.1]
    split <;> omega
  | succ n ih =>
    rw [h.2, Nat.cast_succ]
    split
    case isFalse => omega
    rename_i hv
    have aux (a j r : ℤ) (h1 : 0 ≤ a) (h2 : 0 ≤ j) (h3 : a+2*j ≤ n)
        (h4 : 0 ≤ r) (h5 : a+r ≤ n) (h6 : n = 0 ∨ 0 < a ∨ 0 < j ∨ 0 < r) :
        0 < F n a j r := lt_of_le_of_ne (ih a j r).1
          (Ne.symm ((ih a j r).2.mpr ⟨h1,h2,h3,h4,h5,h6⟩))
    have nn := fun a j r => (ih a j r).1
    let p := F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1)
    have pn : 0 ≤ p := add_nonneg (add_nonneg (add_nonneg (nn ..) (nn ..)) (nn ..)) (nn ..)
    have cn := mul_nonneg hv.1 (nn (a-1) j r)
    have gn := add_nonneg (nn (a+1) (j-1) r) (nn (a+1) (j-1) (r-1))
    have wk : 0 ≤ (n : ℤ)+a+r := by omega
    refine ⟨add_nonneg (mul_nonneg wk (add_nonneg cn pn)) gn, ?_⟩
    by_cases ht : 0 < a ∨ 0 < j ∨ 0 < r
    · have wp : 0 < (n : ℤ)+a+r := by omega
      have hp : 0 < ((n : ℤ)+a+r) * (a * F n (a-1) j r + p) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1)) := by
        by_cases hg : 0 < j ∧ r = 0
        · exact add_pos_of_nonneg_of_pos (mul_nonneg wk (add_nonneg cn pn))
            (add_pos_of_pos_of_nonneg (aux _ _ _ (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)) (nn ..))
        apply add_pos_of_pos_of_nonneg _ gn
        apply mul_pos wp
        by_cases hc : 0 < a ∧ (n = 0 ∨ 1 < a ∨ 0 < j ∨ 0 < r)
        · exact add_pos_of_pos_of_nonneg (mul_pos hc.1 (aux _ _ _ (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega))) pn
        apply add_pos_of_nonneg_of_pos cn
        have f0 := nn a j r
        have f1 := nn a j (r-1)
        have f2 := nn a (j-1) r
        have f3 := nn a (j-1) (r-1)
        dsimp [p]
        by_cases hj : 0 < j
        · by_cases hr : r ≤ n
          · have := aux a (j-1) r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            omega
          · have := aux a (j-1) (r-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            omega
        · by_cases hr : r ≤ n
          · have := aux a j r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            omega
          · have := aux a j (r-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            omega
      change ((n : ℤ)+a+r) * (a * F n (a-1) j r + p) + _ ≠ 0 ↔ _
      exact iff_of_true (ne_of_gt hp) (by omega)
    · have hz : ∀ b j r, j < 0 ∨ r < 0 → F n b j r = 0 := by
        intro b j r bad
        by_contra hf
        have := (ih b j r).2.mp hf
        omega
      have za : a = 0 := by omega
      have zj : j = 0 := by omega
      have zr : r = 0 := by omega
      subst a j r
      have zz : (n : ℤ) * F n 0 0 0 = 0 := by
        by_cases hn : n = 0
        · simp [hn]
        have e0 : F n 0 0 0 = 0 := by
          by_contra hne
          have := (ih 0 0 0).2.mp hne
          omega
        simp [e0]
      simp only [zero_mul, zero_add, add_zero, hz 0 0 (0-1) (by omega),
        hz 0 (0-1) 0 (by omega), hz 0 (0-1) (0-1) (by omega),
        hz 1 (0-1) 0 (by omega), hz 1 (0-1) (0-1) (by omega), zz]
      omega
end
theorem two_rows (k f e h v g u : ℤ)
    (hk : 1 ≤ k) (he : 0 < e) (hh : 0 ≤ h)
    (hv : 0 ≤ v) (hg : 0 < g) (hu : 0 ≤ u)
    (ho : e*u ≤ h*g) (hp : f*g ≤ e*v) (hi : h*v ≤ e*g) :
    ((k-1)*f+v)*((k+1)*h+u) + e^2 ≤ (k*e+g)^2 := by
  have hl : 0 ≤ k-1 := by linarith
  have hr : 0 ≤ k+1 := by linarith
  have l : g*((k-1)*f+v) ≤ v*((k-1)*e+g) := by
    linarith only [mul_le_mul_of_nonneg_left hp hl]
  have r : e*((k+1)*h+u) ≤ h*((k+1)*e+g) := by
    linarith only [ho]
  have s := mul_le_mul l r (mul_nonneg he.le
    (add_nonneg (mul_nonneg hr hh) hu))
    (mul_nonneg hv (add_nonneg (mul_nonneg hl he.le) hg.le))
  have b := mul_le_mul_of_nonneg_right hi (mul_nonneg
    (add_nonneg (mul_nonneg hl he.le) hg.le)
    (add_nonneg (mul_nonneg hr he.le) hg.le))
  apply le_of_mul_le_mul_left _ (mul_pos he hg)
  linarith only [s,b]

lemma row_add (x : ℤ → ℤ) (hn : ∀ r, 0 ≤ x r)
    (hi : ∀ a b c, a < b → b < c → x a ≠ 0 → x c ≠ 0 → x b ≠ 0)
    (hl : ∀ r, x (r-1)*x (r+1) ≤ x r^2) (r : ℤ) :
    (x (r-1)+x r)*(x (r+1)+x (r+2)) ≤ (x r + x (r+1))^2 := by
  have h1 := hl r
  have h2 := hl (r+1)
  rw [show r+1-1 = r by omega, show r+1+1 = r+2 by omega] at h2
  have h3 : x (r-1)*x (r+2) ≤ x r*x (r+1) := by
    by_cases hz : x (r-1) = 0 ∨ x (r+2) = 0
    · rw [mul_eq_zero.mpr hz]
      exact mul_nonneg (hn _) (hn _)
    have hz := not_or.mp hz
    have u := lt_of_le_of_ne (hn r) (Ne.symm (hi _ _ _ (by omega) (by omega) hz.1 hz.2))
    have v := lt_of_le_of_ne (hn (r+1)) (Ne.symm (hi _ _ _ (by omega) (by omega) hz.1 hz.2))
    apply le_of_mul_le_mul_left _ (mul_pos u v)
    linarith only [mul_le_mul h1 h2 (mul_nonneg (hn _) (hn _)) (sq_nonneg _)]
  linarith only [h1,h2,h3]

section
variable {F : ℕ → ℤ → ℤ → ℤ → ℤ}
variable (h : (∀ a j r : ℤ, F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) ∧
    (∀ (n : ℕ) (a j r : ℤ), F (n+1) a j r =
      if 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ)+1 ∧ 0 ≤ r ∧ a+r ≤ (n : ℤ)+1 then
        ((n : ℤ)+a+r) * (a * F n (a-1) j r +
          (F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1))) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1))
      else 0))
include h
lemma interval (n : ℕ) (a j : ℤ) :
    ∀ u v w, u < v → v < w → F n a j u ≠ 0 → F n a j w ≠ 0 → F n a j v ≠ 0 := by
  intro u v w huv hvw hu hw
  rw [(entries h ..).2] at hu hw ⊢
  omega

lemma firstRow (n : ℕ) (r : ℤ) :
    F n 0 0 (r-1)*F n 0 0 (r+1) ≤ F n 0 0 r ^ 2 := by
  induction n generalizing r with
  | zero =>
    simp only [h.1]
    split_ifs <;> norm_num
    omega
  | succ n ih =>
    by_cases hi : 1 ≤ r ∧ r ≤ n
    · have eq (s : ℤ) (hs : 0 ≤ s) (ht : s ≤ (n : ℤ)+1) :
          F (n+1) 0 0 s = ((n : ℤ)+s)*(F n 0 0 (s-1)+F n 0 0 s) := by
        have hz (a t : ℤ) : F n a (0-1) t = 0 := by
          by_contra he
          have := (entries h n a (0-1) t).2.mp he
          omega
        rw [h.2, if_pos (by omega)]
        simp only [hz, zero_mul, zero_add, add_zero]
        ring
      rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
      have hh := row_add (F n 0 0) (fun i => (entries h n 0 0 i).1) (interval h n 0 0) ih (r-1)
      rw [show r-1+1 = r by omega, show r-1+2 = r+1 by omega] at hh
      rw [show r+1-1 = r by omega]
      have hw := mul_nonneg (show 0 ≤ (n : ℤ)+(r-1) by omega)
        (show 0 ≤ (n : ℤ)+(r+1) by omega)
      linarith only [mul_le_mul_of_nonneg_left hh hw, sq_nonneg (F n 0 0 (r-1)+F n 0 0 r)]
    · have hb : F (n+1) 0 0 (r-1) = 0 ∨ F (n+1) 0 0 (r+1) = 0 := by
        by_contra! hh
        rw [(entries h ..).2, (entries h ..).2] at hh
        omega
      rw [mul_eq_zero.mpr hb]
      exact sq_nonneg _
end

section
variable {F : ℕ → ℤ → ℤ → ℤ → ℤ}
variable (h : (∀ a j r : ℤ, F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) ∧
    (∀ (n : ℕ) (a j r : ℤ), F (n+1) a j r =
      if 0 ≤ a ∧ 0 ≤ j ∧ a + 2*j ≤ (n : ℤ)+1 ∧ 0 ≤ r ∧ a+r ≤ (n : ℤ)+1 then
        ((n : ℤ)+a+r) * (a * F n (a-1) j r +
          (F n a j r + F n a j (r-1) + F n a (j-1) r + F n a (j-1) (r-1))) +
          (F n (a+1) (j-1) r + F n (a+1) (j-1) (r-1))
      else 0))
include h

lemma nextRow (n : ℕ) (j : ℤ) (hj : 1 ≤ j) (hk : 2*j ≤ (n : ℤ)+1)
    (ho : H2) (hi : H3) (r : ℤ) :
    F (n+1) 0 j (r-1)*F (n+1) 0 j (r+1) ≤ F (n+1) 0 j r ^ 2 := by
  by_cases hb : 1 ≤ r ∧ r ≤ n
  · let P := fun s : ℤ => F n 0 j s + F n 0 j (s-1) + F n 0 (j-1) s + F n 0 (j-1) (s-1)
    let G := fun s : ℤ => F n 1 (j-1) s + F n 1 (j-1) (s-1)
    have eq (s : ℤ) (hs : 0 ≤ s) (ht : s ≤ (n : ℤ)+1) :
        F (n+1) 0 j s = ((n : ℤ)+s)*P s + G s := by
      rw [h.2, if_pos (by omega)]
      simp only [P,G,zero_mul,zero_add,add_zero]
    have nn := fun a j r => (entries h n a j r).1
    have pn (s : ℤ) : 0 ≤ P s :=
      add_nonneg (add_nonneg (add_nonneg (nn ..) (nn ..)) (nn ..)) (nn ..)
    have gn (s : ℤ) : 0 ≤ G s := add_nonneg (nn ..) (nn ..)
    have pe : 0 < P r := by
      have he : F n 0 (j-1) r ≠ 0 := (entries h ..).2.mpr (by omega)
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
        (add_nonneg (nn ..) (nn ..)) (lt_of_le_of_ne (nn ..) (Ne.symm he))) (nn ..)
    have ge : 0 < G r := by
      have he : F n 1 (j-1) (r-1) ≠ 0 := (entries h ..).2.mpr (by omega)
      exact add_pos_of_nonneg_of_pos (nn ..) (lt_of_le_of_ne (nn ..) (Ne.symm he))
    have o : ∀ s : ℤ, 0 ≤ s → s ≤ n → P s * G (s+1) ≤ P (s+1) * G s := ho F h n j hj hk
    have om := o (r-1) (by omega) (by omega)
    rw [show r-1+1=r by omega] at om
    have hh := two_rows ((n : ℤ)+r) (P (r-1)) (P r) (P (r+1)) (G (r-1)) (G r) (G (r+1))
      (by omega) pe (pn _) (gn _) ge (gn _) (o r (by omega) hb.2) om (hi F h n j hj hk r hb.1 hb.2)
    rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),eq _ (by omega) (by omega),
      ← add_sub_assoc, ← add_assoc (n : ℤ) r 1]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hh
  · have hz : F (n+1) 0 j (r-1) = 0 ∨ F (n+1) 0 j (r+1) = 0 := by
      by_contra! hh
      rw [(entries h ..).2, (entries h ..).2] at hh
      omega
    rw [mul_eq_zero.mpr hz]
    exact sq_nonneg _
end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_24563.main := by
  rintro ⟨F,h,hb⟩ ho hi k j hj
  dsimp only
  have eq := hb k j hj
  have nn (r : ℤ) := (entries h k 0 j r).1
  have lc (r : ℤ) : F k 0 j (r-1) * F k 0 j (r+1) ≤ F k 0 j r ^ 2 := by
    by_cases hz : j = 0
    · subst j
      exact firstRow h k r
    cases k with
    | zero => omega
    | succ n => exact nextRow h n j (by omega) (by omega) ho hi r
  refine ⟨?_,?_,?_⟩
  · intro N
    rw [eq]
    exact add_nonneg (nn _) (nn _)
  · intro N
    rw [eq,eq,eq]
    have t := row_add (F k 0 j) nn (interval h k 0 j) lc ((N : ℤ)-k+1)
    rw [show (N : ℤ)-k+1-1=N-k by omega,
        show (N : ℤ)-k+1+1=↑(N+2 : ℕ)-k by omega,
        show (N : ℤ)-k+1+2=↑(N+2 : ℕ)-k+1 by omega,
        show (N : ℤ)-k+1=↑(N+1 : ℕ)-k by omega] at t
    rw [show (N : ℤ)-k+1=↑(N+1 : ℕ)-k by omega,
        show (↑(N+1 : ℕ) : ℤ)-k+1=↑(N+2 : ℕ)-k by omega]
    exact t
  · intro a b c hab hbc ha hc
    rw [eq] at ha hc ⊢
    have hu : F k 0 j ((a : ℤ)-k) ≠ 0 ∨ F k 0 j ((a : ℤ)-k+1) ≠ 0 := by omega
    have hw : F k 0 j ((c : ℤ)-k) ≠ 0 ∨ F k 0 j ((c : ℤ)-k+1) ≠ 0 := by omega
    have he : F k 0 j ((b : ℤ)-k) ≠ 0 := by
      rw [(entries h ..).2, (entries h ..).2] at hu hw
      rw [(entries h ..).2]
      omega
    have := nn ((b : ℤ)-k)
    have := nn ((b : ℤ)-k+1)
    omega

end OMA.R_arxiv_2611_24563_R2
