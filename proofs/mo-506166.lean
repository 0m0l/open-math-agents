import OMAStatements.S_mo_506166
import Mathlib

namespace OMA.Aux506166

abbrev Ambient := ℤ × ℤ × ℤ × ℤ

def good (v : Ambient) : Prop :=
  (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 ≤ v.2.2.1 ∧ 0 ≤ v.2.2.2) ∨
  (v.1 = 1 ∧ (0 ≤ v.2.2.1 ∨ 0 ≤ v.2.2.2)) ∨ 2 ≤ v.1

def S : AddSubmonoid Ambient where
  carrier := {v | good v}
  zero_mem' := by left; decide
  add_mem' := by
    rintro ⟨d,c,x,y⟩ ⟨e,k,u,v⟩ h₁ h₂
    change good (d,c,x,y) at h₁
    change good (e,k,u,v) at h₂
    change good (d+e,c+k,x+u,y+v)
    simp only [good] at *
    omega

def a : S := ⟨(0,0,1,0), by left; decide⟩
def b : S := ⟨(0,0,0,1), by left; decide⟩
def w (n : ℕ) : S := ⟨(1,n,0,0), by right; left; simp⟩

theorem factor (t : S) : t = 0 ∨ (∃ v, t = a+v) ∨ ∃ v, t = b+v := by
  rcases t with ⟨⟨d,c,x,y⟩,ht⟩
  change good (d,c,x,y) at ht
  have h : (d=0 ∧ c=0 ∧ x=0 ∧ y=0) ∨ good (d,c,x-1,y) ∨ good (d,c,x,y-1) := by
    simp only [good] at *
    omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ha | hb
  · exact Or.inl rfl
  · right; left
    refine ⟨⟨(d,c,x-1,y),ha⟩, Subtype.ext ?_⟩
    change (d,c,x,y) = (0+d,0+c,1+(x-1),0+y)
    simp
  · right; right
    refine ⟨⟨(d,c,x,y-1),hb⟩, Subtype.ext ?_⟩
    change (d,c,x,y) = (0+d,0+c,0+x,1+(y-1))
    simp

theorem miss (n : ℕ) (t : S) : a+b+t ≠ w n := by
  rcases t with ⟨⟨d,c,x,y⟩,ht⟩
  change good (d,c,x,y) at ht
  intro he
  have hv := congrArg Subtype.val he
  change (0+0+d,0+0+c,1+0+x,0+1+y) = (1,(n : ℤ),0,0) at hv
  simp only [Prod.mk.injEq] at hv
  simp only [good] at ht
  omega

instance : UniqueSums S := UniqueSums.of_injective_addHom S.subtype.toAddHom Subtype.val_injective inferInstance

universe v

abbrev Field2 := ULift.{v} (ZMod 2)
abbrev R := AddMonoidAlgebra Field2.{v} S
noncomputable abbrev mon (t : S) : R.{v} := AddMonoidAlgebra.single t 1
noncomputable abbrev I : Ideal R.{v} := Ideal.span {mon a}
noncomputable abbrev J : Ideal R.{v} := Ideal.span {mon b}
noncomputable abbrev IJ := (I ⊓ J : Ideal R.{v})
noncomputable abbrev K : Submodule R.{v} ↥IJ.{v} := Submodule.comap IJ.{v}.subtype (I * J)

theorem mon_mul (u w : S) : mon.{v} u * mon w = mon (u+w) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

theorem both (n : ℕ) : mon (w n) ∈ IJ.{v} := by
  constructor
  · apply Ideal.mem_span_singleton.mpr
    let v : S := ⟨(1,n,-1,0), by right; left; simp⟩
    refine ⟨mon v, ?_⟩
    rw [mon_mul]
    congr 1
    apply Subtype.ext
    change ((1,(n : ℤ),0,0) : Ambient) = (0+1,0+(n : ℤ),1+(-1),0+0)
    simp
  · apply Ideal.mem_span_singleton.mpr
    let v : S := ⟨(1,n,0,-1), by right; left; simp⟩
    refine ⟨mon v, ?_⟩
    rw [mon_mul]
    congr 1
    apply Subtype.ext
    change ((1,(n : ℤ),0,0) : Ambient) = (0+1,0+(n : ℤ),0+0,1+(-1))
    simp

noncomputable def element (n : ℕ) : IJ.{v} := ⟨mon (w n),both n⟩

theorem coeff_zero {p : R.{v}} (hp : p ∈ I * J) (n : ℕ) : p.coeff (w n) = 0 := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton,mon_mul] at hp
  obtain ⟨z,rfl⟩ := hp
  exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ (miss n)

theorem ne_coord {i j : ℕ} (h : i ≠ j) : w i ≠ w j := by
  intro he
  have hv := congrArg (fun t : S => t.val.2.1) he
  change (i : ℤ) = (j : ℤ) at hv
  exact h (by exact_mod_cast hv)

theorem distinct_mem (n l : ℕ) (hne : n ≠ l) :
    mon.{v} (w n) - mon (w l) ∉ I * J := by
  intro hh
  have h0 := coeff_zero.{v} hh n
  have hn := ne_coord hne
  simpa [mon, AddMonoidAlgebra.coeff_single_apply, hn, Ne.symm hn] using h0

noncomputable def coset (n : ℕ) := Submodule.Quotient.mk (p := K.{v}) (element.{v} n)

theorem separate {A : Type*} [CommRing A] (U V : Ideal A) (e : ℕ → U)
    (sep : ∀ n l, n ≠ l → (e n : A) - (e l : A) ∉ V) :
    Function.Injective (fun n => Submodule.Quotient.mk (p := Submodule.comap U.subtype V) (e n)) := by
  intro n l h
  by_contra hn
  apply sep n l hn
  exact (Submodule.Quotient.eq (Submodule.comap U.subtype V) (x := e n) (y := e l)).mp h

theorem coset_inj : Function.Injective coset.{v} :=
  separate IJ.{v} (I * J) element.{v} distinct_mem.{v}

theorem inj : Function.Injective (fun n : ULift.{v} (Fin 3) => coset.{v} n.down.val) :=
  coset_inj.comp (Fin.val_injective.comp ULift.down_injective)

abbrev Q := R.{v} ⧸ (I ⊔ J : Ideal R)

noncomputable def constants : Field2.{v} →+* Q :=
  (Ideal.Quotient.mk (I ⊔ J)).comp AddMonoidAlgebra.singleZeroRingHom

theorem onto : Function.Surjective constants.{v} := by
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v, by rw [map_add,hu,hv,map_add]⟩
  | single t r =>
    rcases factor t with rfl | ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact ⟨r,rfl⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.mem_sup_left
      apply Ideal.mem_span_singleton.mpr
      exact ⟨AddMonoidAlgebra.single v r, by simp [mon, AddMonoidAlgebra.single_mul_single]⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.mem_sup_right
      apply Ideal.mem_span_singleton.mpr
      exact ⟨AddMonoidAlgebra.single v r, by simp [mon, AddMonoidAlgebra.single_mul_single]⟩

end OMA.Aux506166

open OMA.Aux506166

universe v

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  have hh := h R (mon a) (mon b) (by simp [mon]) (by simp [mon])
  have hf := (Cardinal.mk_le_of_injective inj).trans (hh.trans (Cardinal.mk_le_of_surjective onto))
  norm_num [Field2, Cardinal.mk_fintype, ZMod.card] at hf
