import OMAStatements.S_mo_318966
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_318966_pf

open CategoryTheory CategoryTheory.Limits

theorem phi_pow {R : Type} [CommRing R] (I : Ideal R) (f : R →+* R)
    (hf : ∀ a, f a - a ∈ I^2) : ∀ m : ℕ, ∀ x ∈ I^m, x - f x ∈ I^(m+1) := by
  have h2 : ∀ a, a - f a ∈ I^2 := fun a => by
    have := (I^2).neg_mem (hf a); simpa using this
  intro m
  induction m with
  | zero =>
    intro x _
    exact Ideal.pow_le_pow_right (by norm_num) (h2 x)
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro x hx y hy
      have e : x * y - f (x * y) = (x - f x) * y + f x * (y - f y) := by
        rw [map_mul]; ring
      rw [e]
      refine Ideal.add_mem _ ?_ ?_
      · have := Ideal.mul_mem_mul (ih x hx) hy
        rwa [← pow_succ] at this
      · have hfx : f x ∈ I^m := by
          have : f x = x - (x - f x) := by ring
          rw [this]
          exact Ideal.sub_mem _ hx (Ideal.pow_le_pow_right (by omega) (ih x hx))
        have := Ideal.mul_mem_mul hfx (h2 y)
        rwa [← pow_add] at this
    · intro x y hx hy
      have e : x + y - f (x + y) = (x - f x) + (y - f y) := by rw [map_add]; ring
      rw [e]; exact Ideal.add_mem _ hx hy

theorem part1 : ∀ (R : Type) [CommRing R] (I : Ideal R), OMA.S_mo_318966.complete R I →
      ∀ f : R →+* R, (∀ a, f a - a ∈ I^2) → Function.Bijective f := by
  intro R _ I hc f hf
  have hφ := phi_pow I f hf
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply hc.1
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hφ n a ih
      rwa [ha, sub_zero] at this
  · intro b
    let u : ℕ → R := fun n => Nat.rec 0 (fun _ y => b + (y - f y)) n
    have hu0 : u 0 = 0 := rfl
    have hus : ∀ n, u (n+1) = b + (u n - f (u n)) := fun n => rfl
    have hstep : ∀ n, u (n+1) - u n ∈ I^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : u (n+1+1) - u (n+1) = (u (n+1) - u n) - f (u (n+1) - u n) := by
          rw [hus (n+1), map_sub]; linear_combination (-1:R) * hus n
        rw [e]; exact hφ n _ ih
    have hcau : ∀ m n : ℕ, m ≤ n → u n - u m ∈ I^m := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have e : u (n+1) - u m = (u (n+1) - u n) + (u n - u m) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.pow_le_pow_right hmn (hstep n)) ih
    obtain ⟨x, hx⟩ := hc.2 u hcau
    refine ⟨x, ?_⟩
    symm
    rw [← sub_eq_zero]
    apply hc.1
    intro n
    cases n with
    | zero => simp
    | succ m =>
      have e : b - f x = -(x - u (m+1)) + ((x - u m) - f (x - u m)) := by
        rw [map_sub]; linear_combination (-1:R) * hus m
      rw [e]
      exact Ideal.add_mem _ ((I^(m+1)).neg_mem (hx (m+1))) (hφ m _ (hx m))

end OMA.S_mo_318966_pf

open CategoryTheory CategoryTheory.Limits OMA.S_mo_318966_pf in
theorem OMA.solution : type_of% @OMA.S_mo_318966.main := by
  refine ⟨part1, ?_⟩
  intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M hLM
  have h : F.map a = L.hom ≫ G.map b ≫ M.inv := by
    rw [reassoc_of% hLM]; simp
  let e : F.obj (image a) ≅ G.obj (image b) :=
    (PreservesImage.iso F a).symm ≪≫ image.eqToIso h ≪≫
      asIso (image.preComp L.hom (G.map b ≫ M.inv)) ≪≫
      (image.compIso (G.map b) M.inv).symm ≪≫ PreservesImage.iso G b
  refine ⟨e, ?_⟩
  intro W _ stalk φ
  exact (φ.naturality e.hom).symm
