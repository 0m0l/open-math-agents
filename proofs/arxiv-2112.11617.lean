import OMAStatements.S_arxiv_2112_11617
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

open OMA.S_arxiv_2112_11617
open scoped BigOperators


private def weight (a : Index 2) : Nat :=
  5 ^ (2 * a.1.val + a.2.toNat)

private def key (a : Fin 4 → Index 2) : Nat :=
  ∑ i, weight (a i)

private def t (a : Fin 4 → Index 2) : GaussianInt :=
  match key a with
  | 52 => ⟨0, 1⟩
  | 152 => ⟨0, -1⟩
  | 252 => ⟨0, 1⟩
  | 56 => ⟨-1, 0⟩
  | 256 => ⟨1, 0⟩
  | 60 => ⟨0, -1⟩
  | 160 => ⟨0, -1⟩
  | 260 => ⟨0, -1⟩
  | _ => 0

private def s (a : Index 2) : GaussianInt := if a.2 then -1 else 1

private def e (a b : Index 2) : GaussianInt :=
  if b = partner a then s a else 0

private def f (a b c d : Index 2) : GaussianInt :=
  e a b * e c d + e a c * e d b + e a d * e b c

private def p (i j k l : Index 2) : GaussianInt :=
  ∑ a : Index 2, ∑ b : Index 2,
    t ![a,b,i,j] * t ![partner a,partner b,k,l] * s a * s b

private def raw (i j k l m n o q : Index 2) : GaussianInt :=
  if f j l n q = 0 then 0 else
    p i j k l * p m n o q * e i m * e o k * f j l n q

private def term (a : Fin 8 → Index 2) : GaussianInt :=
  if a 4 = partner (a 0) then
    if a 6 = partner (a 2) then
      raw (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
    else 0
  else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem real_t : ∀ a : Fin 4 → Index 2,
    star (t a) = (∏ i : Fin 4, s (a i)) * t (partner ∘ a) := by
  decide

private def sumN : (n : Nat) → ((Fin n → Index 2) → GaussianInt) → GaussianInt
  | 0, g => g Fin.elim0
  | n+1, g => ∑ x : Index 2, sumN n (fun a => g (Fin.cons x a))

private theorem sumN_eq (n : Nat) (g : (Fin n → Index 2) → GaussianInt) :
    sumN n g = ∑ a, g a := by
  induction n with
  | zero =>
    simp [sumN]
    exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    rw [sumN]
    simp_rw [ih]
    calc
      _ = ∑ z : Index 2 × (Fin n → Index 2), g (Fin.cons z.1 z.2) :=
        (Fintype.sum_prod_type _).symm
      _ = ∑ a, g a := (Fin.consEquiv (fun _ : Fin (n+1) => Index 2)).sum_comp g

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sum_t : (∑ a : Fin 8 → Index 2, term a) = ⟨96, 0⟩ := by
  rw [← sumN_eq]
  change (∑ i : Index 2, ∑ j : Index 2, ∑ k : Index 2, ∑ l : Index 2,
    ∑ m : Index 2, ∑ n : Index 2, ∑ o : Index 2, ∑ q : Index 2,
      if m = partner i then if o = partner k then raw i j k l m n o q else 0 else 0) = _
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
  decide

private noncomputable def T (a : Fin 4 → Index 2) : ℂ := GaussianInt.toComplex (t a)

private theorem map_s (a : Index 2) : GaussianInt.toComplex (s a) = sign a := by
  by_cases h : a.2 = true <;> simp [s, sign, h]

private theorem map_e (a b : Index 2) : GaussianInt.toComplex (e a b) = epsilon a b := by
  by_cases h : b = partner a <;> simp [e, epsilon, h, map_s]

private theorem map_f (a b c d : Index 2) :
    GaussianInt.toComplex (f a b c d) = epsilonFour a b c d := by
  simp [f, epsilonFour, map_e]

private theorem map_p (i j k l : Index 2) :
    GaussianInt.toComplex (p i j k l) = paired T i j k l := by
  simp [p, paired, T, map_s]

private theorem map_term (a : Fin 8 → Index 2) :
    GaussianInt.toComplex (term a) =
      paired T (a 0) (a 1) (a 2) (a 3) * paired T (a 4) (a 5) (a 6) (a 7) *
        epsilon (a 0) (a 4) * epsilon (a 6) (a 2) * epsilonFour (a 1) (a 3) (a 5) (a 7) := by
  have h : term a =
      p (a 0) (a 1) (a 2) (a 3) * p (a 4) (a 5) (a 6) (a 7) *
        e (a 0) (a 4) * e (a 6) (a 2) * f (a 1) (a 3) (a 5) (a 7) := by
    have inv : ∀ x : Index 2, partner (partner x) = x := by decide
    by_cases hm : a 4 = partner (a 0)
    · by_cases ho : a 6 = partner (a 2)
      · simp only [term, hm, ho, if_true, raw]
        split <;> simp_all
      · have hk : a 2 ≠ partner (a 6) := by
          intro hk
          apply ho
          rw [hk, inv]
        simp [term, hm, ho, e, hk]
    · simp [term, hm, e]
  rw [h]
  simp [map_p, map_e, map_f]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_11617.main) := by
  intro h
  have hs : ∀ (a : Fin 4 → Index 2) (σ : Equiv.Perm (Fin 4)), T (a ∘ σ) = T a := by
    intro a σ
    have hk : key (a ∘ σ) = key a := Equiv.sum_comp σ (fun i => weight (a i))
    unfold T t
    rw [hk]
  have hr : ∀ a, star (T a) = (∏ i : Fin 4, sign (a i)) * T (partner ∘ a) := by
    intro a
    have hh := congrArg GaussianInt.toComplex (real_t a)
    rw [map_mul, map_prod] at hh
    simp only [map_s] at hh
    have hh' : GaussianInt.toComplex (star (t a)) = star (T a) := by
      change (↑(star (t a)) : ℂ) = star (↑(t a) : ℂ)
      rw [GaussianInt.toComplex_def₂, GaussianInt.toComplex_def₂]
      apply Complex.ext <;> simp
    rw [hh'] at hh
    exact hh
  have hz := h 2 (by decide) T hs hr
  have he : thetaTwo T = GaussianInt.toComplex (⟨96, 0⟩ : GaussianInt) := by
    rw [← sum_t, map_sum]
    simp only [map_term, thetaTwo]
  rw [he] at hz
  norm_num [GaussianInt.toComplex_def₂] at hz
