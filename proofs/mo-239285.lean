import OMAStatements.S_mo_239285
import Mathlib
open OMA.S_mo_239285
namespace Mo239285Proof
private def flip : Equiv.Perm X := Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap false true)
private def G : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x, g (flip x) = flip (g x)}
  one_mem' := by intro x; rfl
  mul_mem' := by intro a b ha hb x; change a (b (flip x)) = _; rw [hb, ha]; rfl
  inv_mem' := by intro a ha x; apply a.injective; simpa using (ha (a.symm x)).symm
private def z : G := ⟨flip, fun _ => rfl⟩
end Mo239285Proof
open Mo239285Proof hiding flip
 theorem OMA.solution : type_of% @OMA.S_mo_239285.main := by
  classical
  refine ⟨G, ?_, ?_, ?_⟩
  · intro p hp
    change ∀ x, p (Mo239285Proof.flip x) = Mo239285Proof.flip (p x)
    intro x
    obtain ⟨g,h⟩ := hp {x, Mo239285Proof.flip x}
    rw [← h x (by simp), ← h (Mo239285Proof.flip x) (by simp)]
    exact g.property x
  · intro A
    let k := (A.image Prod.fst).sup id + 1
    have lt : ∀ a ∈ A, a.1 < k := by
      intro a ha
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst ha))
    refine ⟨(k,false), Set.infinite_range_of_injective (f := fun n : ℕ => (k+n,false)) (fun a b h => by simpa using congrArg Prod.fst h) |>.mono ?_⟩
    rintro _ ⟨n,rfl⟩
    let p := Equiv.prodCongr (Equiv.swap k (k+n)) (Equiv.refl Bool)
    refine ⟨⟨p, fun x => rfl⟩, ?_, ?_⟩
    · intro a ha
      have h := lt a ha
      exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) rfl
    · simp [p]
  · rintro M hom sap ⟨e⟩
    let c := e z
    have comm (a : aut M) (x : ℕ) : a.val (c.val x) = c.val (a.val x) := by
      obtain ⟨b,rfl⟩ := e.surjective a
      have h : b*z = z*b := Subtype.ext (Equiv.ext b.property)
      exact congrArg (fun t : aut M => t.val x) (show e b * c = c * e b by simpa [c] using congrArg e h)
    have hc : c ≠ 1 := by
      intro h
      have h' : z = 1 := e.injective (h.trans e.map_one.symm)
      have hh := congrArg (fun t : G => (t.val (0,false)).2) h'
      change true = false at hh
      contradiction
    obtain ⟨x,hx⟩ : ∃ x, c.val x ≠ x := by
      by_contra! h
      exact hc (Subtype.ext (Equiv.ext h))
    let B : Finset ℕ := {x,c.val x}
    have hb : {x} ⊆ B := by simp [B]
    obtain ⟨f,h,hf,hh,he,hd⟩ := sap {x} B B hb hb
    obtain ⟨a,ha⟩ := hom B f hf
    obtain ⟨b,hb'⟩ := hom B h hh
    have eqx : a.val x = b.val x := by rw [ha x (by simp [B]), hb' x (by simp [B])]; exact he x (by simp)
    have eqy : f (c.val x) = h (c.val x) := by rw [← ha _ (by simp [B]), ← hb' _ (by simp [B]), comm, comm, eqx]
    exact hx (by simpa using hd _ (by simp [B]) _ (by simp [B]) eqy)
