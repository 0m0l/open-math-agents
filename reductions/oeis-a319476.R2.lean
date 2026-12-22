import OMAStatements.S_oeis_a319476
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Rev

/-! A square array rotated inside the rook board realizes the conjectured upper bound. -/

namespace A319476RotatedRooks

open OMA.S_oeis_a319476

private def twist (n : ℕ) : Equiv.Perm (Fin n × Fin n) where
  toFun u := (u.2,u.1.rev)
  invFun u := (u.2.rev,u.1)
  left_inv u := by simp
  right_inv u := by simp

private def placement (n : ℕ) : Equiv.Perm (Fin (n*n)) :=
  (finProdFinEquiv.symm.trans (twist n)).trans finProdFinEquiv

private theorem placed {n : ℕ} (u : Fin n × Fin n) :
    placement n (finProdFinEquiv u) = finProdFinEquiv (u.2,u.1.rev) := by
  simp [placement,twist]

private theorem val_code {n : ℕ} (u : Fin n × Fin n) :
    ((finProdFinEquiv u : Fin (n*n)) : ℤ) = (u.2 : ℤ)+(n:ℤ)*u.1 := by
  change ((u.2.val+n*u.1.val : ℕ):ℤ) = _
  push_cast <;> rfl

private theorem val_rev {n : ℕ} (x : Fin n) : (x.rev : ℤ) = (n:ℤ)-1-x := by
  change ((n-(x.val+1):ℕ):ℤ) = _
  have := x.isLt
  omega

private def delta (x y : ℕ) := if x≤y then y-x else x-y

private theorem delta_zero (x : ℕ) : delta x 0=x := by
  unfold delta
  split_ifs <;> omega

private theorem delta_lt {n : ℕ} (x y : Fin n) : delta x y<n := by
  have := x.isLt
  have := y.isLt
  unfold delta
  split_ifs <;> omega

private theorem sq_delta (x y : ℕ) : ((delta x y : ℕ):ℤ)^2=((x:ℤ)-y)^2 := by
  unfold delta
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · rw [Nat.cast_sub (by omega : y≤x)]

private def shapes (n : ℕ) : Finset ℕ :=
  ((Finset.range n ×ˢ Finset.range n).image fun p => p.1^2+p.2^2)

private def scaled (n s : ℕ) : ℤ := ((n:ℤ)^2+1)*(s:ℤ)

private theorem distance {n : ℕ} (u v : Fin n × Fin n) :
    (((finProdFinEquiv u:Fin (n*n)):ℤ)-(finProdFinEquiv v:Fin (n*n)))^2+
      (((placement n (finProdFinEquiv u):Fin (n*n)):ℤ)-(placement n (finProdFinEquiv v):Fin (n*n)))^2 =
      scaled n (delta u.1 v.1^2+delta u.2 v.2^2) := by
  rw [placed,placed,val_code,val_code,val_code,val_code]
  unfold scaled
  push_cast
  rw [sq_delta,sq_delta,val_rev,val_rev]
  ring

private theorem support {n : ℕ} (hn : 0<n) :
    dists (n*n) (placement n) = ((shapes n).erase 0).image (scaled n) := by
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hd
    have hne : x≠y := (Finset.mem_filter.mp hxy).2
    obtain ⟨u,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨v,rfl⟩ := finProdFinEquiv.surjective y
    let s := delta u.1 v.1^2+delta u.2 v.2^2
    have hs : s∈shapes n := by
      refine Finset.mem_image.mpr ⟨(delta u.1 v.1,delta u.2 v.2),?_,rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (delta_lt _ _),Finset.mem_range.mpr (delta_lt _ _)⟩
    have hs0 : s≠0 := by
      intro he
      have h1 : delta u.1 v.1=0 ∧ delta u.2 v.2=0 := by simpa [s] using he
      apply hne
      apply congrArg finProdFinEquiv
      apply Prod.ext <;> apply Fin.ext
      · have hh:=h1.1
        unfold delta at hh
        split_ifs at hh <;> omega
      · have hh:=h1.2
        unfold delta at hh
        split_ifs at hh <;> omega
    exact Finset.mem_image.mpr ⟨s,Finset.mem_erase.mpr ⟨hs0,hs⟩,(distance u v).symm⟩
  · intro hd
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hs0,hm⟩ := Finset.mem_erase.mp hs
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    let u : Fin n × Fin n := (⟨i,Finset.mem_range.mp hi⟩,⟨j,Finset.mem_range.mp hj⟩)
    let v : Fin n × Fin n := (⟨0,hn⟩,⟨0,hn⟩)
    have hne : finProdFinEquiv u ≠ finProdFinEquiv v := by
      intro he
      have h := finProdFinEquiv.injective he
      have h₁ := congrArg (fun z : Fin n × Fin n => z.1.val) h
      have h₂ := congrArg (fun z : Fin n × Fin n => z.2.val) h
      change i=0 at h₁
      change j=0 at h₂
      simp [h₁,h₂] at hs0
    refine Finset.mem_image.mpr ⟨(finProdFinEquiv u,finProdFinEquiv v),Finset.mem_filter.mpr ⟨by simp,hne⟩,?_⟩
    have hd := distance u v
    simpa [u,v,delta_zero] using hd

theorem placement_exact {n : ℕ} (hn : 0<n) :
    (dists (n*n) (placement n)).card = b (n-1)-1 := by
  rw [support hn]
  have hi : Function.Injective (scaled n) := by
    intro x y h
    have hp : (0:ℤ)<(n:ℤ)^2+1 := by positivity
    have he : (x:ℤ)=(y:ℤ) := mul_left_cancel₀ hp.ne' h
    exact_mod_cast he
  rw [Finset.card_image_of_injective _ hi]
  have hz : 0∈shapes n := Finset.mem_image.mpr ⟨(0,0),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn,Finset.mem_range.mpr hn⟩,by decide⟩
  rw [Finset.card_erase_of_mem hz]
  unfold b shapes
  rw [show n-1+1=n by omega]

theorem upper_bound {n : ℕ} (hn : 1≤n) : a (n^2) ≤ b (n-1)-1 := by
  rw [pow_two,←placement_exact hn]
  unfold a
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨placement n,Finset.mem_univ _,rfl⟩

end A319476RotatedRooks


namespace OMA.R_oeis_a319476_R2
open OMA.S_oeis_a319476 A319476RotatedRooks

/-- An explicit configuration realizes the full rotated-grid distance set. -/
def H1 : Prop := ∀ n : ℕ, 0<n → ∃ σ : Equiv.Perm (Fin (n*n)),
  (dists (n*n) σ).card = b (n-1)-1

/-- Every configuration has at least this many squared distances. -/
def H2 : Prop := ∀ n : ℕ, 0<n → ∀ σ : Equiv.Perm (Fin (n*n)),
  b (n-1)-1 ≤ (dists (n*n) σ).card

theorem grid_realizes : H1 := by
  intro n hn
  exact ⟨_, A319476RotatedRooks.placement_exact hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319476.main := by
  intro exactGrid optimal n hn
  obtain ⟨σ,hσ⟩ := exactGrid n hn
  rw [pow_two]
  unfold a
  apply le_antisymm
  · exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩)).trans hσ.le
  · apply Finset.le_min'
    intro v hv
    obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hv
    exact optimal n hn τ
end OMA.R_oeis_a319476_R2
