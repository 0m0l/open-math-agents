import OMAStatements.S_mo_509808
import Mathlib
open OMA.S_mo_509808 Finset Equiv
private theorem e (m k : ℚ) (h : m ≠ 0) : ∃ p : Perm ℚ, Aut p ∧ ∀ x, p x = m*x+k := by
  let p : Perm ℚ := { toFun := fun x => m*x+k, invFun := fun y => (y-k)/m, left_inv := by intro x; field_simp; ring, right_inv := by intro y; field_simp; ring }
  refine ⟨p, ⟨p.injective.injOn, ?_⟩, fun _ => rfl⟩
  intro x _ y _ z _ t
  change (z = x+t*(y-x)) ↔ m*z+k = m*x+k+t*(m*y+k-(m*x+k))
  constructor
  · rintro rfl; ring
  · intro e
    apply (mul_right_inj' h).mp
    linear_combination e
private theorem p (a b c d : ℚ) (h : a ≠ b) (h' : c ≠ d) : ∃ p : Perm ℚ, Aut p ∧ p a = c ∧ p b = d := by
  let m := (d-c)/(b-a)
  have n : b-a ≠ 0 := sub_ne_zero.mpr h.symm
  obtain ⟨p,hp,F⟩ := e m (c-m*a) (div_ne_zero (sub_ne_zero.mpr h'.symm) n)
  refine ⟨p,hp, ?_, ?_⟩ <;> rw [F] <;> dsimp [m] <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_509808.main := by
  refine ⟨?_, p, ?_⟩
  · intro A f hf
    by_cases k : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
    · obtain ⟨a,ha,b,hb,hab⟩ := k
      obtain ⟨p,hp,hpa,hpb⟩ := p a b (f a) (f b) hab (fun h => hab (hf.1 ha hb h))
      refine ⟨p,hp,?_⟩
      intro x hx
      let t := (x-a)/(b-a)
      have r : R t a b x := by unfold R t; field_simp [sub_ne_zero.mpr hab.symm]; ring
      have H := (hp.2 a trivial b trivial x trivial t).mp r
      have G := (hf.2 a ha b hb x hx t).mp r
      unfold R at H G
      rwa [hpa,hpb,← G] at H
    · by_cases n : A.Nonempty
      · obtain ⟨a,ha⟩ := n
        obtain ⟨p,hp,F⟩ := e 1 (f a-a) one_ne_zero
        refine ⟨p,hp,?_⟩
        intro x hx
        have : a = x := by by_contra h; exact k ⟨a,ha,x,hx,h⟩
        subst x
        rw [F]; ring
      · obtain ⟨p,hp,_⟩ := e 1 0 one_ne_zero
        exact ⟨p,hp,fun x hx => (n ⟨x,hx⟩).elim⟩
  · refine ⟨{0,1},{0,1,2},?_,?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with (rfl | rfl | rfl) <;> simp
    · rintro ⟨f,g,hf,hg,H,D⟩
      have a (u : ℚ → ℚ) (hu : Emb (↑({0,1,2} : Finset ℚ)) u) : R 2 (u 0) (u 1) (u 2) := (hu.2 0 (by simp) 1 (by simp) 2 (by simp) 2).mp (by norm_num [R])
      have F := a f hf
      have G := a g hg
      unfold R at F G
      rw [H 0 (by simp),H 1 (by simp),← G] at F
      have := D 2 (by simp) 2 (by simp) F
      norm_num at this

