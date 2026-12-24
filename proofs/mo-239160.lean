import OMAStatements.S_mo_239160
import Mathlib

namespace OMA.P_mo_239160
open OMA.S_mo_239160

def phi (s : Equiv.Perm Ax) (p : Ax → Equiv.Perm V) (t : T) : T := fun i => p i (t (s i))

theorem phi_inj (s : Equiv.Perm Ax) (p : Ax → Equiv.Perm V) : Function.Injective (phi s p) := by
  intro t t' h
  funext j
  have := congrFun h (s.symm j)
  simp only [phi, Equiv.apply_symm_apply] at this
  exact (p _).injective this

theorem perms_of_bits (b : Bits) (hb : PermBits b) :
    ∃ p : Ax → Equiv.Perm V, ∀ i x y, b i x y = true ↔ p i x = y := by
  choose f hf hu using hb.1
  have hinj : ∀ i, Function.Injective (f i) := by
    intro i x x' h
    obtain ⟨z, -, hz⟩ := hb.2 i (f i x)
    have h1 := hz x (hf i x)
    have h2 := hz x' (h ▸ hf i x')
    rw [h1, h2]
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hinj i)), ?_⟩
  intro i x y
  simp only [Equiv.ofBijective_apply]
  constructor
  · intro h; exact (hu i x y h).symm
  · rintro rfl; exact hf i x

end OMA.P_mo_239160

open OMA.S_mo_239160 OMA.P_mo_239160 in
theorem OMA.solution : type_of% @OMA.S_mo_239160.main := by
  classical
  intro L M _ _ U k
  constructor
  · rintro ⟨⟨s, p, rfl⟩, hk⟩
    let b : Bits := fun i x y => decide (p i x = y)
    have hU : M.image (fun t i => p i (t (s i))) = M.image (phi s p) := rfl
    refine ⟨s, b, M.filter (fun t => phi s p t ∈ L), ⟨⟨?_, ?_⟩, Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
    · intro i x
      exact ⟨p i x, by simp [b], fun y hy => by simpa [b, eq_comm] using hy⟩
    · intro i y
      exact ⟨(p i).symm y, by simp [b], fun x hx => by
        simp only [b, decide_eq_true_eq] at hx; rw [← hx]; simp⟩
    · rw [hU] at hk
      have : M.image (phi s p) ∩ L = (M.filter (fun t => phi s p t ∈ L)).image (phi s p) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hL⟩; exact ⟨t, ⟨ht, hL⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hL⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hL⟩
      rw [this, Finset.card_image_of_injective _ (phi_inj s p)] at hk
      exact hk
    · intro t ht u hu
      simp only [Finset.mem_filter] at ht
      by_contra hcon
      push Not at hcon
      have : u = phi s p t := by
        funext i
        have := hcon i
        simp only [b, Bool.not_eq_false, decide_eq_true_eq] at this
        exact this.symm
      exact hu (this ▸ ht.2)
    · ext u
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, b,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, funext fun i => h i⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, fun i => rfl⟩
  · rintro ⟨s, b, marked, ⟨hb, hsub, hk, hfeas⟩, rfl⟩
    obtain ⟨p, hp⟩ := perms_of_bits b hb
    have hdec : decode M s b = M.image (phi s p) := by
      ext u
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hp]
      constructor
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, funext fun i => h i⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, fun i => rfl⟩
    rw [hdec]
    refine ⟨⟨s, p, rfl⟩, le_trans hk ?_⟩
    have hmaps : ∀ t ∈ marked, phi s p t ∈ M.image (phi s p) ∩ L := by
      intro t ht
      refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (hsub ht), ?_⟩
      by_contra hL
      obtain ⟨i, hi⟩ := hfeas t ht _ hL
      have := (hp i (t (s i)) (phi s p t i)).mpr rfl
      rw [hi] at this
      exact Bool.false_ne_true this
    calc marked.card = (marked.image (phi s p)).card :=
          (Finset.card_image_of_injective _ (phi_inj s p)).symm
      _ ≤ _ := Finset.card_le_card (fun u hu => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
          exact hmaps t ht)
