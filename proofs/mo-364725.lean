import OMAStatements.S_mo_364725
import Mathlib

-- Problem: mo-364725
-- Credit: @mjkang-estrella

/-!
# A finite counterexample to acyclic extension

The proof is existential. The obstruction comes from the sum, over several
primes, of the ranks lost by the *same* integral boundary minor.

Here is a guide to the argument. Throughout, the size of a face is its number
of vertices. Augmented chains include the empty face.

* `span_induction` deduces from the proposed extension property a spanning
  acyclic subcomplex in any chosen degree d. Its top boundary is injective
  and every integral cycle of size d has a filling there.
* `obstruction` cuts fillings into disjoint pieces. A family detected
  independently modulo one prime in each piece has independent integral
  boundaries on the shared vertices. Their total number is bounded by the
  number of shared faces of size d.
* `large_losses` constructs a square nonsingular minor of signed simplex
  incidence whose total rank loss exceeds even that bound.
* `attached_bound` and `conditional_disproof` isolate the only geometric
  input, `AttachmentLemma`. The rest of the proof constructs its witnesses.
* `Horn.family` builds a finite presentation with ordered face maps for the
  old minor and separate attachments for the cyclic prime powers in its
  cokernel. The presentation is exact on cochains with values in ℚ/ℤ.
* `Horn.Table.Root.Place.exactX` realizes the presentation on a finite ordered
  vertex set while preserving the old faces. A matching removes the extra
  cochain coordinates. Characters into ℚ/ℤ detect integral homology.
* `Horn.Original.other` verifies the modular detection condition by pairing
  with a cochain taking values in the quotient by the column space over the
  relevant prime field. This proves `attachment` and yields the contradiction.

All steps use finite complexes. No topological realization theorem is needed.
-/

/-! ## 1. Augmented chains, duality, spanning subcomplexes and the count

Work with all degrees together. The cone operator contracts the augmented
simplex. On an exact subcomplex projectivity gives a linear choice of
fillings. This lets us dualize using the complement pairing over ℤ.

The induction for the spanning subcomplex adds a cone with an acyclic
intersection, applies the proposed extension to the Alexander dual, and
restricts back. Finally a divisibility descent turns each modular detection
statement into integral independence.
-/
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725

abbrev F (m : ℕ) := Finset (Fin m)
abbrev CX (m : ℕ) := Finset (F m)
abbrev Ch (m : ℕ) := F m → ℤ
variable {m : ℕ}

def Closed (X : CX m) := ∀ ⦃s⦄, s ∈ X → ∀ ⦃t⦄, t ⊆ s → t ∈ X

def On (X : CX m) (c : Ch m) := ∀ s, s ∉ X → c s = 0

def ExactC (X : CX m) := ∀ c : Ch m, On X c → bd c = 0 →
    ∃ d : Ch m, On X d ∧ bd d = c

def del (i : Fin m) : Module.End ℤ (Ch m) where
  toFun c s := if i ∈ s then 0 else sgn s i * c (insert i s)
  map_add' c d := by funext s; split <;> simp [*,mul_add]
  map_smul' n c := by funext s; split <;> simp [*,mul_left_comm]

theorem del_apply (i : Fin m) (c : Ch m) (s : F m) :
    del i c s = if i ∈ s then 0 else sgn s i * c (insert i s) := rfl

theorem sgn_insert_self (i : Fin m) (s : F m) : sgn (insert i s) i = sgn s i := by
  simp [sgn,Finset.filter_insert]

theorem bd_sum (c : Ch m) : bd c = (∑ i, del i) c := by
  funext s
  rw [bd,LinearMap.sum_apply,Finset.sum_apply]
  have h : Finset.univ \ s = Finset.univ.filter (fun i => i ∉ s) := by ext; simp
  rw [h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi,sgn_insert_self,del_apply]

def D (m : ℕ) : Module.End ℤ (Ch m) := ∑ i, del i

@[simp] theorem D_apply (c : Ch m) : D m c = bd c := (bd_sum c).symm

theorem bd_zero : bd (0 : Ch m) = 0 := by rw [← D_apply,map_zero]
theorem bd_add (c d : Ch m) : bd (c+d) = bd c + bd d := by
  simp only [← D_apply,map_add]
theorem bd_sub (c d : Ch m) : bd (c-d) = bd c - bd d := by
  simp only [← D_apply,map_sub]

theorem sgn_insert_lt {i j : Fin m} (h : i < j) {s : F m} (hi : i ∉ s) :
    sgn (insert i s) j = -sgn s j := by
  unfold sgn
  rw [Finset.filter_insert,if_pos h,Finset.card_insert_of_notMem
    (by intro hv; exact hi (Finset.mem_filter.mp hv).1),pow_succ]
  ring

theorem sgn_insert_ge {i j : Fin m} (h : j ≤ i) (s : F m) :
    sgn (insert i s) j = sgn s j := by
  simp [sgn,Finset.filter_insert,not_lt.mpr h]

theorem del_anti {i j : Fin m} (h : i < j) :
    del i * del j = -(del j * del i) := by
  apply LinearMap.ext; intro c; funext s
  simp only [Module.End.mul_apply,LinearMap.neg_apply,Pi.neg_apply,del_apply]
  by_cases hi : i ∈ s
  · simp [hi]
  by_cases hj : j ∈ s
  · simp [hj]
  simp [hi,hj,h.ne,h.ne',sgn_insert_lt h hi,sgn_insert_ge h.le,Finset.insert_comm j i]
  ring

theorem del_square (i : Fin m) : del i * del i = 0 := by
  apply LinearMap.ext; intro c; funext s
  simp [del_apply]

theorem bd_bd (c : Ch m) : bd (bd c) = 0 := by
  have h : ∑ i : Fin m, ∑ j : Fin m, (if i < j then del i * del j else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (if j < i then del j * del i else 0) :=
    Finset.sum_comm
  have he (i j : Fin m) : del i * del j =
      (if i < j then del i * del j else 0) - (if j < i then del j * del i else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij,not_lt.mpr hij.le]
    · subst j; simp [del_square]
    · simp [hij,not_lt.mpr hij.le,del_anti hij]
  rw [bd_sum,bd_sum,← Module.End.mul_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 1; arg 2; ext i; arg 2; ext j
    rw [he i j]
  simp only [Finset.sum_sub_distrib,h,sub_self,LinearMap.zero_apply]

theorem On.mono {X Y : CX m} {c : Ch m} (hc : On X c) (h : X ⊆ Y) : On Y c :=
  fun s hs => hc s (fun hx => hs (h hx))

theorem On.sub {X : CX m} {c d : Ch m} (hc : On X c) (hd : On X d) : On X (c-d) :=
  fun s hs => by rw [Pi.sub_apply, hc s hs, hd s hs,sub_zero]

theorem On.add {X : CX m} {c d : Ch m} (hc : On X c) (hd : On X d) : On X (c+d) :=
  fun s hs => by rw [Pi.add_apply, hc s hs, hd s hs,add_zero]

theorem On.boundary {X : CX m} {c : Ch m} (hc : On X c) (hx : Closed X) : On X (bd c) := by
  intro s hs
  apply Finset.sum_eq_zero
  intro i _
  rw [hc _ (fun h => hs (hx h (Finset.subset_insert _ _))),mul_zero]

def mask (X : CX m) : Module.End ℤ (Ch m) where
  toFun c s := if s ∈ X then c s else 0
  map_add' _ _ := by funext s; split <;> simp [*]
  map_smul' _ _ := by funext s; split <;> simp [*]

theorem mask_apply (X : CX m) (c : Ch m) (s : F m) :
    mask X c s = if s ∈ X then c s else 0 := rfl

theorem mask_on (X : CX m) (c : Ch m) : On X (mask X c) :=
  fun s hs => by rw [mask_apply,if_neg hs]

theorem On.mask_eq {X : CX m} {c : Ch m} (hc : On X c) : mask X c = c := by
  funext s
  by_cases hs : s ∈ X
  · rw [mask_apply,if_pos hs]
  rw [mask_apply,if_neg hs,hc s hs]

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

theorem sgn_sq (s : F m) (v : Fin m) : sgn s v * sgn s v = 1 := by
  unfold sgn
  rw [← mul_pow]; simp

theorem sgn_cross (s : F m) (i v : Fin m) (hi : i ∉ s) (hv : v ∉ s) (hne : i ≠ v) :
    sgn (insert v s) i * sgn (insert i s) v = -(sgn s v * sgn s i) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [sgn_insert_lt h hi,sgn_insert_ge h.le]; ring
  · rw [sgn_insert_lt h hv,sgn_insert_ge h.le]; ring

def liftAt (v : Fin m) : Module.End ℤ (Ch m) where
  toFun c s := if v ∈ s then sgn s v * c (s.erase v) else 0
  map_add' c d := by funext s; split <;> simp [*,mul_add]
  map_smul' n c := by funext s; split <;> simp [*,mul_left_comm]

theorem liftAt_apply (v : Fin m) (c : Ch m) (s : F m) :
    liftAt v c s = if v ∈ s then sgn s v * c (s.erase v) else 0 := rfl

theorem liftAt_anti {v i : Fin m} (hne : i ≠ v) :
    del i * liftAt v + liftAt v * del i = 0 := by
  apply LinearMap.ext; intro c; funext s
  simp only [Module.End.mul_apply,LinearMap.add_apply,Pi.add_apply,del_apply,liftAt_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hv : v ∈ s
  · obtain ⟨t,ht,rfl⟩ : ∃ t : F m, v ∉ t ∧ s = insert v t :=
      ⟨s.erase v,Finset.notMem_erase _ _,(Finset.insert_erase hv).symm⟩
    by_cases hi : i ∈ t
    · simp [hi,ht,hne]
    simp only [Finset.mem_insert,hne,hi,ht,hne.symm,or_false,
      ↓reduceIte, Finset.erase_insert ht,Finset.insert_comm i v,sgn_insert_self]
    rw [Finset.erase_insert (by simp [ht,hne.symm]),← mul_assoc,
      sgn_cross t i v hi ht hne]
    ring
  · simp [hv,hne.symm]

theorem liftAt_diag (v : Fin m) :
    del v * liftAt v + liftAt v * del v = 1 := by
  apply LinearMap.ext; intro c; funext s
  by_cases hv : v ∈ s
  · have hs : sgn (s.erase v) v = sgn s v := by
      rw [← sgn_insert_self,Finset.insert_erase hv]
    simp [del_apply,liftAt_apply,hv,Finset.insert_erase hv,hs,← mul_assoc,sgn_sq]
  · simp [del_apply,liftAt_apply,hv,sgn_insert_self,← mul_assoc,sgn_sq]

theorem cone_identity (v : Fin m) (c : Ch m) :
    bd (liftAt v c) + liftAt v (bd c) = c := by
  have he : D m * liftAt v + liftAt v * D m = 1 := by
    unfold D
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
      Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun i _ hi => liftAt_anti hi),
      liftAt_diag]
  rw [← D_apply,← D_apply,← Module.End.mul_apply,← Module.End.mul_apply,
    ← LinearMap.add_apply,he,Module.End.one_apply]

theorem cone_exact (v : Fin m) {X : CX m} (hv : ∀ s ∈ X, insert v s ∈ X) : ExactC X := by
  intro c hc h
  refine ⟨liftAt v c,?_,?_⟩
  · intro s hs
    rw [liftAt_apply]
    split
    · next hm =>
        rw [hc _ (fun he => hs (by simpa [Finset.insert_erase hm] using hv _ he)),mul_zero]
    · rfl
  · simpa [h] using cone_identity v c

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

theorem linear_fill {X : CX m} (he : ExactC X) :
    ∃ T : Module.End ℤ (Ch m), (∀ c, On X (T c)) ∧
      ∀ c, On X c → bd c = 0 → bd (T c) = c := by
  let A := (D m).comp (mask X)
  have ha : LinearMap.range A.rangeRestrict = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective ha
  have hsec (x : LinearMap.range A) : bd (mask X (g x)) = x.val := by
    have h := LinearMap.congr_fun hg x
    have hh := congrArg (fun z : LinearMap.range A => z.val) h
    rw [← D_apply]
    exact hh
  let P := mask X - (mask X).comp (g.comp A.rangeRestrict)
  have hp (x : Ch m) : P x = mask X x - mask X (g (A.rangeRestrict x)) := rfl
  have hp' (x : Ch m) : P x ∈ LinearMap.range A := by
    obtain ⟨y,hy,hy'⟩ := he (P x) (by rw [hp]; exact (mask_on _ _).sub (mask_on _ _))
      (by rw [hp,bd_sub,hsec,sub_eq_zero,← D_apply]; rfl)
    exact ⟨y,by change D m (mask X y) = _; rw [D_apply,hy.mask_eq,hy']⟩
  let Q := P.codRestrict (LinearMap.range A) hp'
  refine ⟨(mask X).comp (g.comp Q),fun x => mask_on _ _,?_⟩
  intro c hc h
  change bd (mask X (g (Q c))) = c
  rw [hsec]
  change P c = c
  have hz : A.rangeRestrict c = 0 := by
    apply Subtype.ext
    change D m (mask X c) = 0
    rw [hc.mask_eq,D_apply,h]
  rw [hp,hz,map_zero,map_zero,sub_zero,hc.mask_eq]

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

def dual (X : CX m) : CX m := Finset.univ.filter (fun s => sᶜ ∉ X)
@[simp] theorem mem_dual {X : CX m} {s : F m} : s ∈ dual X ↔ sᶜ ∉ X := by simp [dual]
@[simp] theorem dual_dual (X : CX m) : dual (dual X) = X := by ext; simp

theorem dual_mono {X Y : CX m} (h : X ⊆ Y) : dual Y ⊆ dual X :=
  fun _ hs => mem_dual.mpr (fun hx => mem_dual.mp hs (h hx))

theorem Closed.dual_closed {X : CX m} (h : Closed X) : Closed (dual X) := by
  intro s hs t hts
  apply mem_dual.mpr
  intro ht
  exact mem_dual.mp hs (h ht (compl_le_compl hts))

def paritySign (s : F m) : ℤ := (-1)^(∑ v ∈ s, v.val)

theorem paritySign_sq (s : F m) : paritySign s * paritySign s = 1 := by
  unfold paritySign; rw [← mul_pow];simp

theorem paritySign_erase (s : F m) {v : Fin m} (hv : v ∈ s) :
    paritySign (s.erase v) = paritySign s * (-1)^v.val := by
  have h : paritySign s = paritySign (s.erase v) * (-1)^v.val := by
    unfold paritySign
    rw [← pow_add,Finset.sum_erase_add _ _ hv]
  rw [h,mul_assoc,← mul_pow]
  simp

theorem sgn_compl (s : F m) (v : Fin m) : sgn sᶜ v = (-1)^v.val * sgn s v := by
  have h : (s.filter (· < v)).card + (sᶜ.filter (· < v)).card = v.val := by
    have h₁ : s.filter (· < v) = (Finset.Iio v).filter (· ∈ s) := by ext; simp [and_comm]
    have h₂ : sᶜ.filter (· < v) = (Finset.Iio v).filter (· ∉ s) := by ext; simp [and_comm]
    rw [h₁,h₂,Finset.card_filter_add_card_filter_not,Fin.card_Iio]
  have he : sgn sᶜ v * sgn s v = (-1)^v.val := by
    unfold sgn
    rw [← pow_add,add_comm,h]
  rw [← he,mul_assoc,sgn_sq,mul_one]

def unitFace (s : F m) : Ch m := Pi.single s 1

theorem unit_on {X : CX m} {s : F m} (hs : s ∈ X) : On X (unitFace s) := by
  intro t ht
  rw [unitFace,Pi.single_apply,if_neg (show t ≠ s by rintro rfl; contradiction)]

theorem del_unit (s : F m) (i : Fin m) :
    del i (unitFace s) = if i ∈ s then sgn s i • unitFace (s.erase i) else 0 := by
  funext t
  rw [del_apply,unitFace,Pi.single_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi,Pi.smul_apply,unitFace,Pi.single_apply,smul_eq_mul]
    by_cases ht : t = s.erase i
    · subst t
      have he : sgn (s.erase i) i = sgn s i := by
        rw [← sgn_insert_self, Finset.insert_erase hi]
      simp [he,Finset.insert_erase hi]
    by_cases h : i ∈ t
    · simp [h,ht]
    have he : insert i t ≠ s := by
      rintro rfl
      exact ht (Finset.erase_insert h).symm
    simp [he,ht]
  · have he : insert i t ≠ s := by rintro rfl; simp at hi
    simp [hi,he]

def pairing (c : Ch m) : Ch m →ₗ[ℤ] ℤ where
  toFun x := (fun s => paritySign s * c sᶜ) ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem pairing_unit (c : Ch m) (s : F m) : pairing c (unitFace s) = paritySign s * c sᶜ := by
  change (fun t => paritySign t * c tᶜ) ⬝ᵥ Pi.single s (1:ℤ) = _
  rw [dotProduct_single,mul_one]

theorem pairing_ext {f g : Ch m →ₗ[ℤ] ℤ} (h : ∀ s, f (unitFace s) = g (unitFace s)) : f=g := by
  apply LinearMap.ext
  intro x
  have he : x = ∑ s, x s • unitFace s := by
    simp only [unitFace,← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

theorem pairing_surj (f : Ch m →ₗ[ℤ] ℤ) : ∃ c, pairing c = f := by
  refine ⟨fun s => paritySign sᶜ * f (unitFace sᶜ),pairing_ext ?_⟩
  intro s
  rw [pairing_unit,compl_compl,← mul_assoc,paritySign_sq,one_mul]

theorem pairing_bd (c x : Ch m) : pairing (bd c) x = pairing c (bd x) := by
  suffices he : pairing (bd c) = (pairing c).comp (D m) by rw [he,LinearMap.comp_apply,D_apply]
  apply pairing_ext
  intro s
  rw [pairing_unit,LinearMap.comp_apply,D,bd_sum,LinearMap.sum_apply,Finset.sum_apply,
    Finset.mul_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [del_apply,del_unit]
  by_cases hi : i ∈ s
  · rw [if_pos hi,if_neg (by simpa using hi : i ∉ sᶜ),map_smul,pairing_unit,
      Finset.compl_erase,paritySign_erase s hi,sgn_compl,smul_eq_mul]
    ring
  · rw [if_neg hi,if_pos (Finset.mem_compl.mpr hi),map_zero,mul_zero]

theorem pairing_vanish {c x : Ch m} {X : CX m} (hc : On (dual X) c) (hx : On X x) :
    pairing c x = 0 := by
  change ∑ s, paritySign s * c sᶜ * x s = 0
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h : s ∈ X
  · rw [hc _ (by simpa using h),mul_zero,zero_mul]
  · rw [hx s h,mul_zero]

theorem dual_exact (v : Fin m) {X : CX m} (hx : Closed X) (he : ExactC X) :
    ExactC (dual X) := by
  intro c hc hz
  obtain ⟨T,ht,hfill⟩ := linear_fill he
  let d := liftAt v c
  have hd : bd d = c := by simpa [d,hz] using cone_identity v c
  obtain ⟨b,hb⟩ := pairing_surj ((pairing d).comp T)
  refine ⟨d - bd b,?_,by rw [bd_sub,hd,bd_bd,sub_zero]⟩
  intro t ht'
  have htc : tᶜ ∈ X := by simpa using ht'
  have hu := unit_on htc
  have hy : On X (unitFace tᶜ - T (bd (unitFace tᶜ))) := hu.sub (ht _)
  have hzy : bd (unitFace tᶜ - T (bd (unitFace tᶜ))) = 0 := by
    rw [bd_sub,hfill _ (hu.boundary hx) (bd_bd _),sub_self]
  obtain ⟨w,hw,hew⟩ := he _ hy hzy
  have heq := pairing_vanish hc hw
  rw [← hd,pairing_bd,hew,map_sub,sub_eq_zero] at heq
  have hbb : pairing (bd b) (unitFace tᶜ) = pairing d (T (bd (unitFace tᶜ))) := by
    rw [pairing_bd,hb,LinearMap.comp_apply]
  rw [← hbb,pairing_unit,pairing_unit,compl_compl] at heq
  have h₂ := congrArg (fun z => paritySign tᶜ * z) heq
  simp only [← mul_assoc,paritySign_sq,one_mul] at h₂
  exact sub_eq_zero.mpr h₂

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

def gradePart (k : ℕ) (c : Ch m) : Ch m := fun s => if s.card = k then c s else 0

theorem grade_bd (k : ℕ) (c : Ch m) (s : F m) :
    bd (gradePart k c) s = if s.card+1=k then bd c s else 0 := by
  unfold bd
  by_cases h : s.card + 1 = k
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [gradePart,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,if_pos h]
  rw [if_neg h]
  apply Finset.sum_eq_zero
  intro i hi
  rw [gradePart,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,if_neg h,mul_zero]

theorem grade_bd_succ (k : ℕ) (c : Ch m) :
    bd (gradePart (k+1) c) = gradePart k (bd c) := by
  funext s
  simp [grade_bd,gradePart]

theorem grade_cycle (k : ℕ) {c : Ch m} (h : bd c = 0) : bd (gradePart k c) = 0 := by
  funext s
  rw [grade_bd,h,Pi.zero_apply,ite_self]

theorem On.grade {X : CX m} {c : Ch m} (h : On X c) (k : ℕ) :
    On X (gradePart k c) := by
  intro s hs
  simp [gradePart,h s hs]

theorem grade_eq (k : ℕ) {c : Ch m} (h : ∀ s, c s ≠ 0 → s.card = k) :
    gradePart k c = c := by
  funext s
  by_cases hz : c s = 0
  · simp [gradePart,hz]
  simp [gradePart,h _ hz]

theorem exact_to_acyclic {X : CX m} (h : ExactC X) : Acyclic (X.erase ∅) := by
  intro p c hc hz
  obtain ⟨d,hd,he⟩ := h c (fun s hs => by
    by_contra hne
    exact hs (Finset.mem_of_mem_erase (hc s hne).1)) (funext hz)
  refine ⟨gradePart (p+2) d,?_,?_⟩
  · intro s hs
    unfold gradePart at hs
    split at hs
    · next hcard =>
        have hm : s ∈ X := by by_contra h'; exact hs (hd s h')
        exact ⟨Finset.mem_erase.mpr ⟨by intro h'; rw [h',Finset.card_empty] at hcard; omega,hm⟩,
          hcard⟩
    · contradiction
  intro s
  rw [grade_bd_succ,he,grade_eq _ (fun t ht => (hc t ht).2)]

theorem acyclic_to_exact {Y : CX m} (v : Fin m) (hv : {v} ∈ Y) (h : Acyclic Y) :
    ExactC (insert ∅ Y) := by
  intro c hc hz
  have fill (k : ℕ) : ∃ d, On (insert ∅ Y) d ∧ bd d = gradePart k c := by
    cases k with
    | zero =>
      refine ⟨liftAt v (gradePart 0 c),?_,by simpa [grade_cycle 0 hz] using cone_identity v (gradePart 0 c)⟩
      intro s hs
      rw [liftAt_apply]
      split
      · next hvs =>
        have he : (s.erase v).card ≠ 0 := by
          intro he
          have he' := Finset.card_eq_zero.mp he
          have hh := Finset.insert_erase hvs
          rw [he'] at hh
          exact hs (Finset.mem_insert_of_mem (hh ▸ hv))
        simp [gradePart,he]
      · rfl
    | succ p =>
      have hj : IsChain Y p (gradePart (p+1) c) := by
        intro s hs
        unfold gradePart at hs
        split at hs
        · next hcard =>
          have hm : s ∈ insert ∅ Y := by by_contra h'; exact hs (hc s h')
          rcases Finset.mem_insert.mp hm with he | he
          · rw [he,Finset.card_empty] at hcard; omega
          exact ⟨he,hcard⟩
        · contradiction
      obtain ⟨d,hd,he⟩ := h p _ hj (congrFun (grade_cycle _ hz))
      refine ⟨d,?_,funext he⟩
      intro s hs
      by_contra hne
      exact hs (Finset.mem_insert_of_mem (hd s hne).1)
  choose d hd he using fill
  refine ⟨∑ k ∈ Finset.range (m+1), d k,?_,?_⟩
  · intro s hs
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun k _ => hd k s hs)
  · rw [← D_apply,map_sum]
    funext s
    have hs : s.card ∈ Finset.range (m+1) := by
      have ht := Finset.card_le_univ s
      rw [Fintype.card_fin] at ht
      exact Finset.mem_range.mpr (by omega)
    simp only [Finset.sum_apply,D_apply,he,gradePart,Finset.sum_ite_eq,if_pos hs]

def MO : Prop :=
    ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 0 < n → IsComplex X → HasDim X n →
      (∀ v : Fin m, {v} ∈ X) → Acyclic X →
      ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
        ∀ s : Finset (Fin m), s.card = n → s ∈ Y
end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

theorem erased_complex {X : CX m} (hc : Closed X) : IsComplex (X.erase ∅) := by
  constructor
  · intro s hs
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  intro s hs t ht hts
  exact Finset.mem_erase.mpr ⟨ht.ne_empty,hc (Finset.mem_erase.mp hs).2 hts⟩

theorem adjoin_empty {X : CX m} (hc : IsComplex X) : Closed (insert ∅ X) := by
  intro s hs t hts
  rcases Finset.eq_empty_or_nonempty t with ht | ht
  · simp [ht]
  have hne := (ht.mono hts).ne_empty
  have hm := (Finset.mem_insert.mp hs).resolve_left hne
  exact Finset.mem_insert_of_mem (hc.2 _ hm _ ht hts)

theorem dual_tree (hmo : MO) (d : ℕ) (hm : d+3 ≤ m) (X : CX m)
    (hx : Closed X) (he : ExactC X)
    (hsk : ∀ s : F m, s.card ≤ d → s ∈ X)
    (hsz : ∀ s ∈ X, s.card+2 ≤ m)
    (hmiss : ∃ s : F m, s.card = d+1 ∧ s ∉ X) :
    ∃ Y : CX m, Y ⊆ X ∧ Closed Y ∧ ExactC Y ∧
      (∀ s : F m, s.card ≤ d → s ∈ Y) ∧ (∀ s ∈ Y, s.card ≤ d+1) := by
  let n := m-d-2
  have hn : 0 < n := by unfold n; omega
  let v : Fin m := ⟨0,by omega⟩
  have hc := hx.dual_closed
  have hs (a : Fin m) : {a} ∈ (dual X).erase ∅ := by
    apply Finset.mem_erase.mpr
    refine ⟨by simp,mem_dual.mpr ?_⟩
    intro ha
    have hh := hsz _ ha
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_singleton] at hh
    omega
  have hd : HasDim ((dual X).erase ∅) n := by
    constructor
    · obtain ⟨s,hs,ht⟩ := hmiss
      have hp : sᶜ.card = n+1 := by
        rw [Finset.card_compl,Fintype.card_fin,hs]
        unfold n
        omega
      refine ⟨sᶜ,Finset.mem_erase.mpr ⟨?_,by simpa using ht⟩,hp⟩
      intro h
      rw [h,Finset.card_empty] at hp
      omega
    intro s hs
    have hne := mem_dual.mp (Finset.mem_erase.mp hs).2
    have hgt : ¬ sᶜ.card ≤ d := fun h => hne (hsk _ h)
    rw [Finset.card_compl,Fintype.card_fin] at hgt
    unfold n
    omega
  obtain ⟨Y,hy,hcY,hdY,heY,hskY⟩ := hmo n m _ hn (erased_complex hc) hd hs
    (exact_to_acyclic (dual_exact v hx he))
  have hY := adjoin_empty hcY
  have hsub : dual X ⊆ insert ∅ Y := by
    intro s ht
    rcases Finset.eq_empty_or_nonempty s with h | h
    · simp [h]
    exact Finset.mem_insert_of_mem (hy (Finset.mem_erase.mpr ⟨h.ne_empty,ht⟩))
  refine ⟨dual (insert ∅ Y), by simpa using dual_mono hsub, hY.dual_closed,
    dual_exact v hY (acyclic_to_exact v (hy (hs v)) heY),?_,?_⟩
  · intro s ht
    apply mem_dual.mpr
    intro hs
    have hle : sᶜ.card ≤ n+1 := by
      rcases Finset.mem_insert.mp hs with h | h
      · simp [h]
      exact hdY.2 _ h
    rw [Finset.card_compl,Fintype.card_fin] at hle
    unfold n at hle
    omega
  intro s hs
  by_contra! h
  have hl : sᶜ.card ≤ n := by
    rw [Finset.card_compl,Fintype.card_fin]
    unfold n
    omega
  have hu : n ≤ (Finset.univ : F m).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    unfold n
    omega
  obtain ⟨t,ht,_,hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hl hu
  exact mem_dual.mp hs (hY (Finset.mem_insert_of_mem (hskY t hcard)) ht)

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

theorem Closed.union {X Y : CX m} (hx : Closed X) (hy : Closed Y) : Closed (X ∪ Y) := by
  intro s hs t ht
  rcases Finset.mem_union.mp hs with h|h
  · exact Finset.mem_union_left _ (hx h ht)
  · exact Finset.mem_union_right _ (hy h ht)

theorem Closed.inter {X Y : CX m} (hx : Closed X) (hy : Closed Y) : Closed (X ∩ Y) :=
  fun _ hs _ ht => Finset.mem_inter.mpr ⟨hx (Finset.mem_inter.mp hs).1 ht,
    hy (Finset.mem_inter.mp hs).2 ht⟩

theorem On.inter {X Y : CX m} {c : Ch m} (hx : On X c) (hy : On Y c) : On (X ∩ Y) c := by
  intro s hs
  by_cases h : s ∈ X
  · exact hy _ (fun h' => hs (Finset.mem_inter.mpr ⟨h,h'⟩))
  · exact hx _ h

theorem On.mask {X : CX m} {c : Ch m} (h : On X c) (Y : CX m) :
    On X (OMA.Aux_S_mo_364725.mask Y c) := by
  intro s hs
  simp [mask_apply,h s hs]

theorem On.rest {X Y : CX m} {c : Ch m} (h : On (X ∪ Y) c) :
    On Y (c - OMA.Aux_S_mo_364725.mask X c) := by
  intro s hs
  by_cases hx : s ∈ X
  · simp [mask_apply,hx]
  · simp [mask_apply,hx,h s (by simp [hx,hs])]

theorem union_exact {X Y : CX m} (hx : Closed X) (hy : Closed Y)
    (hex : ExactC X) (hey : ExactC Y) (hl : ExactC (X ∩ Y)) : ExactC (X ∪ Y) := by
  intro c hc hz
  let a := mask X c
  have ha : On X a := mask_on _ _
  have hb : On Y (c-a) := hc.rest
  have hba : On Y (bd a) := by
    have h := hb.boundary hy
    rw [bd_sub,hz,zero_sub] at h
    intro s hs
    simpa using h s hs
  obtain ⟨l,hL,hl'⟩ := hl (bd a) ((ha.boundary hx).inter hba) (bd_bd a)
  have hax := ha.sub (hL.mono Finset.inter_subset_left)
  have hby := hb.add (hL.mono Finset.inter_subset_right)
  obtain ⟨u,hu,heu⟩ := hex _ hax (by rw [bd_sub,hl',sub_self])
  obtain ⟨v,hv,hev⟩ := hey _ hby (by rw [bd_add,bd_sub,hz,hl']; abel)
  exact ⟨u+v,(hu.mono Finset.subset_union_left).add (hv.mono Finset.subset_union_right),
    by rw [bd_add,heu,hev]; abel⟩

theorem restrict_exact {X Y T : CX m} (hx : Closed X) (hy : Closed Y)
    (ht : T ⊆ X ∪ Y) (he : ExactC T) (hl : ExactC (X ∩ Y))
    (hlt : X ∩ Y ⊆ T) : ExactC (T ∩ X) := by
  intro c hc hz
  obtain ⟨d,hd,hdc⟩ := he c (hc.mono Finset.inter_subset_left) hz
  have hc' : On X c := hc.mono Finset.inter_subset_right
  have ha : On (T ∩ X) (mask X d) := (hd.mask X).inter (mask_on _ _)
  have hb : On Y (d-mask X d) := (hd.mono ht).rest
  have hby := hb.boundary hy
  rw [bd_sub,hdc] at hby
  have hbx := hc'.sub ((mask_on X d).boundary hx)
  obtain ⟨l,hl',hel⟩ := hl _ (hbx.inter hby) (by rw [bd_sub,hz,bd_bd,sub_zero])
  have hsub : X ∩ Y ⊆ T ∩ X := Finset.subset_inter hlt Finset.inter_subset_left
  exact ⟨mask X d+l,ha.add (hl'.mono hsub),by rw [bd_add,hel]; abel⟩

def capCone (X L : CX m) (v : Fin m) (d : ℕ) : CX m :=
  Finset.univ.filter fun s => (s.erase v).card ≤ d ∧ (s.erase v ∈ X → s.erase v ∈ L)

theorem mem_capCone {X L : CX m} {v : Fin m} {d : ℕ} {s : F m} :
    s ∈ capCone X L v d ↔ (s.erase v).card ≤ d ∧ (s.erase v ∈ X → s.erase v ∈ L) := by
  simp [capCone]

theorem capCone_exact (X L : CX m) (v : Fin m) (d : ℕ) :
    ExactC (capCone X L v d) := by
  apply cone_exact v
  intro s hs
  simpa [capCone] using hs

theorem capCone_closed {X L : CX m} (v : Fin m) (d : ℕ)
    (h : ∀ s ∈ X, s.card < d → s ∈ L) : Closed (capCone X L v d) := by
  intro s hs t ht
  have hst := Finset.erase_subset_erase v ht
  obtain ⟨ha,hb⟩ := mem_capCone.mp hs
  refine mem_capCone.mpr ⟨(Finset.card_le_card hst).trans ha,?_⟩
  intro htx
  by_cases he : (t.erase v).card < d
  · exact h _ htx he
  have heq := Finset.eq_of_subset_of_card_le hst (ha.trans (le_of_not_gt he))
  rw [heq] at htx ⊢
  exact hb htx

theorem capCone_card {X L : CX m} {v : Fin m} {d : ℕ} {s : F m}
    (hs : s ∈ capCone X L v d) : s.card ≤ d+1 := by
  have h := (mem_capCone.mp hs).1
  by_cases hv : v ∈ s
  · rw [Finset.card_erase_of_mem hv] at h; omega
  rw [Finset.erase_eq_of_notMem hv] at h; omega

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

/-- An acyclic subcomplex retaining all faces through cardinality d. -/
def Spanning (X T : CX m) (d : ℕ) :=
  T ⊆ X ∧ Closed T ∧ ExactC T ∧ (∀ s ∈ X, s.card ≤ d → s ∈ T) ∧
    ∀ s ∈ T, s.card ≤ d+1

theorem span_induction (hmo : MO) {X : CX m} (hx : Closed X) (he : ExactC X)
    {u v w : Fin m} (hu : {u} ∈ X) (hv : ∀ s ∈ X, v ∉ s) (hw : ∀ s ∈ X, w ∉ s)
    (hne : w ≠ v) (d : ℕ) (hm : d+3 ≤ m) :
    ∃ T : CX m, Spanning X T d := by
  induction d with
  | zero =>
    refine ⟨({u} : F m).powerset,?_,?_,?_,?_,?_⟩
    · intro s hs
      exact hx hu (Finset.mem_powerset.mp hs)
    · intro s hs t ht
      exact Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))
    · apply cone_exact u
      intro s hs
      exact Finset.mem_powerset.mpr (Finset.insert_subset (by simp) (Finset.mem_powerset.mp hs))
    · intro s _ hs
      simp [Finset.card_eq_zero.mp (by omega : s.card=0)]
    intro s hs
    simpa using Finset.card_le_card (Finset.mem_powerset.mp hs)
  | succ d ih =>
    obtain ⟨L,hL,hLc,hLe,hLs,hLsz⟩ := ih (by omega)
    let Y := capCone X L v (d+1)
    have hy : Closed Y := capCone_closed v (d+1) (fun s hs h => hLs s hs (by omega))
    have hxy : X ∩ Y = L := by
      ext s
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨hs,ht⟩
        have h := (mem_capCone.mp ht).2
        rw [Finset.erase_eq_of_notMem (hv s hs)] at h
        exact h hs
      intro hs
      refine ⟨hL hs,mem_capCone.mpr ?_⟩
      rw [Finset.erase_eq_of_notMem (hv s (hL hs))]
      exact ⟨hLsz s hs,fun _ => hs⟩
    have hinter : ExactC (X ∩ Y) := hxy.symm ▸ hLe
    have hwe : ExactC (X ∪ Y) := union_exact hx hy he (capCone_exact _ _ _ _) hinter
    have hwsk (s : F m) (hs : s.card ≤ d+1) : s ∈ X ∪ Y := by
      by_cases h : s ∈ X
      · exact Finset.mem_union_left _ h
      apply Finset.mem_union_right
      refine mem_capCone.mpr ⟨(Finset.card_le_card (Finset.erase_subset v s)).trans hs,?_⟩
      intro h'
      by_cases hvs : v ∈ s
      · exact hLs _ h' (by rw [Finset.card_erase_of_mem hvs]; omega)
      rw [Finset.erase_eq_of_notMem hvs] at h'
      contradiction
    have hwsz (s : F m) (hs : s ∈ X ∪ Y) : s.card+2 ≤ m := by
      rcases Finset.mem_union.mp hs with h|h
      · have h₁ : s ⊆ (Finset.univ.erase v).erase w :=
          Finset.subset_erase.mpr ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _,hv s h⟩,hw s h⟩
        have h₂ := Finset.card_le_card h₁
        rw [Finset.card_erase_of_mem (by simp [hne]),Finset.card_erase_of_mem
          (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin] at h₂
        omega
      have h₁ := capCone_card h
      omega
    have hmiss : ∃ s : F m, s.card = d+1+1 ∧ s ∉ X ∪ Y := by
      have ha : ({w} : F m) ⊆ Finset.univ.erase v := by simp [hne]
      have hb : d+1+1 ≤ (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
        omega
      obtain ⟨s,hs,hsub,hcard⟩ := Finset.exists_subsuperset_card_eq ha (by simp) hb
      refine ⟨s,hcard,?_⟩
      intro hs'
      rcases Finset.mem_union.mp hs' with h|h
      · exact hw s h (hs (by simp))
      have hv' : v ∉ s := fun h => Finset.notMem_erase _ _ (hsub h)
      have hle := (mem_capCone.mp h).1
      rw [Finset.erase_eq_of_notMem hv'] at hle
      omega
    obtain ⟨T,ht,htc,hte,hts,htsz⟩ := dual_tree hmo _ hm _ (hx.union hy) hwe hwsk hwsz hmiss
    have hlt : X ∩ Y ⊆ T := by
      intro s hs
      rw [hxy] at hs
      exact hts _ (hLsz s hs)
    refine ⟨T ∩ X,Finset.inter_subset_right,htc.inter hx,
      restrict_exact hx hy ht hte hinter hlt,?_,?_⟩
    · intro s hs hl
      exact Finset.mem_inter.mpr ⟨hts s hl,hs⟩
    intro s hs
    exact htsz s (Finset.mem_inter.mp hs).1

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ}

theorem descent_int {p : ℕ} (hp : 1 < p) {I : Type} [Fintype I]
    (x : I → Ch m)
    (h : ∀ c : I → ℤ, ∑ i, c i • x i = 0 → ∀ j, (p:ℤ) ∣ c j) :
    LinearIndependent ℤ x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  generalize hn : (c j).natAbs = n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_contra hne
    choose b hb using h c hc
    have h₀ : (p:ℤ) ≠ 0 := by omega
    have hb₀ : ∑ i, b i • x i = 0 := by
      have he : (p:ℤ) • ∑ i, b i • x i = 0 := by
        rw [Finset.smul_sum]
        simpa only [hb,mul_smul] using hc
      funext s
      have hes := congrFun he s
      rw [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hes
      exact (mul_eq_zero.mp hes).resolve_left h₀
    have hj : b j ≠ 0 := by intro hz; apply hne; rw [hb j,hz,mul_zero]
    have hlt : (b j).natAbs < n := by
      rw [← hn,hb j,Int.natAbs_mul,Int.natAbs_natCast]
      have := Int.natAbs_pos.mpr hj; nlinarith
    exact hj (ih _ hlt b hb₀ rfl)

theorem detected_independent {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : 1 < p) (x : I → Ch m) (φ : Ch m →ₗ[ℤ] (I → ZMod p))
    (hφ : ∀ i j, φ (x i) j = if i=j then 1 else 0) : LinearIndependent ℤ x := by
  apply descent_int hp
  intro c hc j
  have he : φ (∑ i, c i • x i) j = 0 := by rw [hc,map_zero]; rfl
  rw [map_sum,Finset.sum_apply,Fintype.sum_eq_single j] at he
  · rw [map_smul,Pi.smul_apply,hφ,if_pos rfl,zsmul_eq_mul,mul_one] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  intro i hi
  rw [map_smul,Pi.smul_apply,hφ,if_neg hi,smul_zero]

theorem private_independent {P : Type} [Fintype P] {n : P → ℕ} (A : P → CX m)
    (ha : ∀ p q, p ≠ q → Disjoint (A p) (A q))
    (x : (p : P) → Fin (n p) → Ch m) (hx : ∀ p i, On (A p) (x p i))
    (hli : ∀ p, LinearIndependent ℤ (x p)) :
    LinearIndependent ℤ (fun i : (Σ p, Fin (n p)) => x i.1 i.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rintro ⟨p,j⟩
  have h := congrArg (mask (A p)) hc
  rw [map_zero,Fintype.sum_sigma,map_sum,Fintype.sum_eq_single p] at h
  · simp only [map_sum,map_smul,(hx p _).mask_eq] at h
    exact (Fintype.linearIndependent_iff.mp (hli p)) (fun i => c ⟨p,i⟩) h j
  intro q hq
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : mask (A p) (x q i) = 0 := by
    funext s
    rw [mask_apply]
    split
    · next hm => exact hx q i s (Finset.disjoint_left.mp (ha p q (Ne.symm hq)) hm)
    · rfl
  rw [map_smul,hzero,smul_zero]

theorem top_inj {T : CX m} {d : ℕ} (ht : ExactC T) (hsz : ∀ s ∈ T, s.card ≤ d+1)
    {x : Ch m} (hx : On T x) (hg : ∀ s, x s ≠ 0 → s.card = d+1) (h : bd x = 0) :
    x = 0 := by
  obtain ⟨y,hy,hyx⟩ := ht x hx h
  funext s
  by_cases hs : x s = 0
  · exact hs
  have hcard := hg s hs
  rw [← hyx]
  apply Finset.sum_eq_zero
  intro v hv
  have hm : insert v s ∉ T := by
    intro hm
    have hle := hsz _ hm
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at hle
    omega
  rw [hy _ hm,mul_zero]

theorem independent_count {I : Type} [Fintype I] (T S : CX m) (d : ℕ)
    (ht : ExactC T) (hsz : ∀ s ∈ T, s.card ≤ d+1) (x : I → Ch m)
    (hx : ∀ i, On T (x i)) (hg : ∀ i s, x i s ≠ 0 → s.card = d+1)
    (hb : ∀ i, On S (bd (x i))) (hl : LinearIndependent ℤ x) :
    Fintype.card I ≤ S.card := by
  let y : I → (↥S → ℤ) := fun i s => bd (x i) s.val
  have hy : LinearIndependent ℤ y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hl c
    apply top_inj ht hsz
    · intro s hs
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [Pi.smul_apply,hx i s hs,smul_zero]
    · intro s hs
      by_contra he
      apply hs
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have h₁ : x i s = 0 := by by_contra hne; exact he (hg i s hne)
      rw [Pi.smul_apply,h₁,smul_zero]
    · rw [← D_apply,map_sum]
      funext s
      by_cases hs : s ∈ S
      · simp only [map_smul,D_apply]
        have h := congrFun hc ⟨s,hs⟩
        rw [Finset.sum_apply]
        rw [Finset.sum_apply] at h
        exact h
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul,D_apply,Pi.smul_apply,hb i s hs,smul_zero]
  simpa only [Module.finrank_pi,Fintype.card_coe] using hy.fintype_card_le_finrank

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m : ℕ} {P : Type} [Fintype P]

def Pure (d : ℕ) (x : Ch m) := ∀ s, x s ≠ 0 → s.card = d

theorem pure_grade (d : ℕ) (x : Ch m) : Pure d (gradePart d x) := by
  intro s hs
  by_contra h
  exact hs (by simp [gradePart,h])

theorem Pure.masked {d : ℕ} {x : Ch m} (h : Pure d x) (A : CX m) :
    Pure d (mask A x) := by
  intro s he
  apply h
  intro hz
  exact he (by simp [mask_apply,hz])

theorem Pure.minus {d : ℕ} {x y : Ch m} (h : Pure d x) (g : Pure d y) :
    Pure d (x-y) := by
  intro s he
  by_contra hn
  have hx : x s = 0 := by by_contra hne; exact hn (h s hne)
  have hy : y s = 0 := by by_contra hne; exact hn (g s hne)
  exact he (by simp [hx,hy])

theorem fill_top {X T S : CX m} {d : ℕ} (ht : Spanning X T d)
    (hsub : S ⊆ X) (hsz : ∀ s ∈ S, s.card = d)
    (z : Ch m) (hz : On S z) (he : bd z = 0) :
    ∃ x, On T x ∧ Pure (d+1) x ∧ bd x = z := by
  have hst : S ⊆ T := fun s hs => ht.2.2.2.1 s (hsub hs) (hsz _ hs).le
  obtain ⟨x,hx,hxz⟩ := ht.2.2.1 z (hz.mono hst) he
  refine ⟨gradePart (d+1) x,hx.grade _,pure_grade _ _,?_⟩
  rw [grade_bd_succ,hxz]
  exact grade_eq _ (fun s hs => hsz _ (by by_contra hn; exact hs (hz s hn)))

theorem obstruction {X T S : CX m} {d : ℕ} (ht : Spanning X T d)
    (hsub : S ⊆ X) (hsz : ∀ s ∈ S, s.card = d)
    (p n : P → ℕ) (hp : ∀ i, 1 < p i)
    (A : P → CX m) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (φ : (i : P) → Ch m →ₗ[ℤ] (Fin (n i) → ZMod (p i)))
    (hφ : ∀ i j, ∃ z, On S z ∧ bd z = 0 ∧
      ∀ k, φ i z k = if j=k then 1 else 0)
    (hcut : ∀ i x, On X x → Pure (d+1) x → On S (bd x) →
        On S (bd (mask (A i) x)) ∧ φ i (bd (mask (A i) x)) = φ i (bd x)) :
    ∑ i, n i ≤ S.card := by
  have hsol (i : P) (j : Fin (n i)) : ∃ y, On T y ∧ On (A i) y ∧ Pure (d+1) y ∧
      On S (bd y) ∧ ∀ k, φ i (bd y) k = if j=k then 1 else 0 := by
    obtain ⟨z,hz,he,hval⟩ := hφ i j
    obtain ⟨x,hx,hpx,hxz⟩ := fill_top ht hsub hsz z hz he
    obtain ⟨h₁,h₂⟩ := hcut i x (hx.mono ht.1) hpx (hxz.symm ▸ hz)
    exact ⟨mask (A i) x,hx.mask _,mask_on _ _,hpx.masked _,h₁,by rw [h₂,hxz]; exact hval⟩
  choose x hx hxa hxg hxb hxv using hsol
  have hli (i : P) : LinearIndependent ℤ (x i) := by
    apply detected_independent (hp i) _ ((φ i).comp (D m))
    intro j k
    rw [LinearMap.comp_apply,D_apply]
    exact hxv i j k
  have hc := independent_count T S d ht.2.2.1 ht.2.2.2.2 (fun z : (Σ p, Fin (n p)) => x z.1 z.2)
    (fun z => hx z.fst z.snd) (fun z => hxg z.fst z.snd)
    (fun z => hxb z.fst z.snd) (private_independent A ha x hxa hli)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using hc
end OMA.Aux_S_mo_364725

/-! ## 2. A signed incidence minor with large total rank loss

Group the vertices into ordered pairs. Freeze a pair in its first-only
state by separating the two parities of the number of such states. In the
resulting signed deletion operator, the two orders of deleting in distinct
pairs cancel. Squaring therefore gives the sum of the unsigned operations
that remove a full pair.

In characteristic p this sum has p-th power zero, so its kernel has
dimension at least the total dimension divided by p. Over ℚ, conjugation
and a weighted skew-symmetry argument bound the kernel dimension by the
size of two central layers. Use divergence of the sum of reciprocal primes
before choosing the number of pairs.

An extra vertex puts the signed deletion operator in a triangular block
matrix with an identity block. Elimination recovers the kernel of the
square. Split the matrix by size and parity, select a sector, take a full
rank square minor there, and encode its entries on an ordered simplex.
Four common initial vertices keep the relevant sizes large enough for the
attachment construction.
-/

namespace OMA.Aux_S_mo_364725

open Module LinearMap

theorem nullity_pow_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (n : ℕ) :
    finrank K ↥(ker (f ^ n)) ≤ n * finrank K ↥(ker f) := by
  induction n with
  | zero => simp; exact ker_eq_bot.mpr (fun _ _ h => h)
  | succ n ih =>
    let W := ker (f ^ (n+1))
    let g := (f ^ n).domRestrict W
    have hg : range g ≤ ker f := by
      rintro _ ⟨x,rfl⟩
      change f ((f ^ n) (x : V)) = 0
      have hx : (f ^ (n+1)) (x : V) = 0 := x.property
      rw [pow_succ'] at hx
      exact hx
    have hk : finrank K ↥(ker g) ≤ finrank K ↥(ker (f ^ n)) := by
      let h : ker g →ₗ[K] ker (f ^ n) :=
        { toFun x := ⟨x.val.val, x.property⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := h)
        (fun _ _ hxy => Subtype.ext (Subtype.ext (congrArg (fun u : ker (f ^ n) => (u : V)) hxy)))
    rw [Nat.succ_mul]
    change finrank K W ≤ _
    rw [← g.finrank_range_add_finrank_ker]
    exact (Nat.add_le_add (Submodule.finrank_mono hg) (hk.trans ih)).trans
      (Nat.add_comm _ _).le

theorem nilpotent_nullity {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (n : ℕ) (h : f ^ n = 0) :
    finrank K V ≤ n * finrank K ↥(ker f) := by
  have h₁ := nullity_pow_le f n
  rw [h] at h₁
  rw [show ker (0 : Module.End K V) = ⊤ from LinearMap.ker_zero] at h₁
  simpa using h₁

theorem central_sq (r : ℕ) :
    (r + 1) * r.centralBinom ^ 2 ≤ (4^r)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (r+1)^2 by positivity)
    calc
      _ = (r+2) * ((r+1) * (r+1).centralBinom)^2 := by ring
      _ = ((r+2) * (2*(2*r+1))^2) * r.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16 * (r+1)^2 * (r+1)) * r.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = 16 * (r+1)^2 * ((r+1) * r.centralBinom^2) := by ring
      _ ≤ 16 * (r+1)^2 * (4^r)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem prime_budget (C : ℕ) :
    ∃ (P : Finset Nat.Primes) (r : ℕ), 3 ≤ r ∧
      (∀ (a : ℕ) (b : Nat.Primes → ℕ), a ≤ 2*r.centralBinom →
        (∀ p ∈ P, 4^r ≤ p.val * b p) →
        C*4^r + P.card*a < ∑ p ∈ P, b p) := by
  obtain ⟨P,hP⟩ : ∃ P : Finset Nat.Primes, (C:ℝ) + 1 <
      ∑ p ∈ P, (1:ℝ) / (p.val:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by
      change (0:ℝ) ≤ 1 / _
      positivity) h)
  let r := (2*P.card)^2 + 3
  refine ⟨P,r,by unfold r; omega,?_⟩
  intro a b ha hb
  have hb' : (C+1)*4^r < ∑ p ∈ P, b p := by
    have h : ((C:ℝ) + 1) * (4:ℝ)^r < ∑ p ∈ P, (b p:ℝ) := by
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hP (by positivity : (0:ℝ) < 4^r))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by exact_mod_cast p.prop.pos)]
      exact_mod_cast (hb p hp).trans_eq (Nat.mul_comm _ _)
    exact_mod_cast h
  have hc : P.card*a ≤ 4^r := by
    apply le_trans (Nat.mul_le_mul_left _ ha)
    rw [← mul_assoc, mul_comm P.card]
    suffices (2*P.card*r.centralBinom)^2 ≤ (4^r)^2 by
      exact le_of_not_gt fun h => (not_lt_of_ge this) (Nat.pow_lt_pow_left h (by decide))
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (show (2*P.card)^2 ≤ r+1 by unfold r; omega)).trans
      (central_sq r)
  rw [add_mul, one_mul] at hb'
  exact lt_of_le_of_lt (Nat.add_le_add_left hc _) hb'

end OMA.Aux_S_mo_364725

namespace OMA.Aux_S_mo_364725

open Module Function LinearMap
abbrev Cube (r : ℕ) := Fin r → Bool × Bool

section Local
variable (R : Type) [Field R] {r : ℕ}

def shift (a b : Bool × Bool) (i : Fin r) : Module.End R (Cube r → R) where
  toFun f s := if s i = a then f (update s i b) else 0
  map_add' f g := by ext s; by_cases h : s i = a <;> simp [h]
  map_smul' c f := by ext s; by_cases h : s i = a <;> simp [h]

theorem shift_apply (a b : Bool × Bool) (i : Fin r) (f : Cube r → R) (s : Cube r) :
    shift R a b i f s = if s i = a then f (update s i b) else 0 := rfl

theorem shift_comm (a b c d : Bool × Bool) {i j : Fin r} (h : i ≠ j) :
    Commute (shift R a b i) (shift R c d j) := by
  show shift R a b i * shift R c d j = shift R c d j * shift R a b i
  apply LinearMap.ext; intro f; funext s
  simp only [Module.End.mul_apply, shift_apply, update_of_ne h, update_of_ne h.symm,
    update_comm h]
  split_ifs <;> rfl

abbrev down (i : Fin r) := shift R (false,false) (true,true) i
abbrev up (i : Fin r) := shift R (true,true) (false,false) i

def lower (r : ℕ) := ∑ i : Fin r, down R i
def raiseOp (r : ℕ) := ∑ i : Fin r, up R i

theorem down_square (i : Fin r) : (down R i)^2 = 0 := by
  apply LinearMap.ext; intro f; funext s
  simp [pow_two, down, shift_apply]

theorem lower_pow_zero (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    lower R r ^ p = 0 := by
  let : CharP (Module.End R (Cube r → R)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap R _) p hp.out.ne_zero
  unfold lower
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert i s hi ih =>
    have hc := Commute.sum_right s (down R) (down R i) fun j hj =>
      shift_comm R _ _ _ _ (show i ≠ j by intro h; exact hi (h.symm ▸ hj))
    rw [Finset.sum_insert hi, add_pow_char_of_commute p hc, ih, add_zero]
    exact pow_eq_zero_of_le hp.out.two_le (down_square R i)

def wt (a : Bool × Bool) : ℕ := a.1.toNat + a.2.toNat
def deg (s : Cube r) : ℕ := ∑ i, wt (s i)

theorem shift_diag (i : Fin r) (f : Cube r → R) (s : Cube r) :
    down R i (up R i f) s - up R i (down R i f) s = (1-(wt (s i) : R))*f s := by
  have hs := update_eq_self i s
  obtain ⟨a,b,h⟩ : ∃ a b, s i = (a,b) := ⟨_,_,rfl⟩
  rw [h] at hs
  cases a <;> cases b <;> simp [down, up, shift_apply, h, hs, wt]; ring

theorem shift_commutator (f : Cube r → R) (s : Cube r) :
    lower R r (raiseOp R r f) s - raiseOp R r (lower R r f) s =
      ((r:R) - deg s) * f s := by
  have h : lower R r * raiseOp R r - raiseOp R r * lower R r =
      ∑ i : Fin r, (down R i * up R i - up R i * down R i) := by
    unfold lower
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold raiseOp
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji =>
      sub_eq_zero.mpr (shift_comm R _ _ _ _ (Ne.symm hji)).eq
  have hx := congrArg (fun g : Module.End R (Cube r → R) => g f s) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, LinearMap.sum_apply,
    Finset.sum_apply, shift_diag, ← Finset.sum_mul] at hx
  rw [Finset.sum_sub_distrib] at hx
  simpa [deg] using hx

end Local
end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function
variable {r : ℕ}

def twist (i : Fin r) := down ℚ i - up ℚ i - (down ℚ i * up ℚ i - up ℚ i * down ℚ i)

theorem twisted_eq (i : Fin r) :
    (1+up ℚ i) * down ℚ i = twist i * (1+up ℚ i) := by
  have h₂ : up ℚ i * up ℚ i = 0 := by
    apply LinearMap.ext; intro f; funext s
    simp [up, shift_apply]
  have h₃ : up ℚ i * down ℚ i * up ℚ i = up ℚ i := by
    apply LinearMap.ext; intro f; funext s
    simp [up,down,shift_apply]
  unfold twist
  simp only [add_mul, one_mul, mul_add, mul_one, sub_mul, mul_assoc (down ℚ i),
    h₂,h₃,mul_zero]
  abel

theorem conjugator (S : Finset (Fin r)) :
    ∃ T : Module.End ℚ (Cube r → ℚ), Injective T ∧
      ∀ i : Fin r, T * down ℚ i = (if i ∈ S then twist i else down ℚ i) * T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ h => h, by simp⟩
  | insert i S hi ih =>
    obtain ⟨T,hT,he⟩ := ih
    refine ⟨(1+up ℚ i)*T, ?_, ?_⟩
    · have h : (1-up ℚ i) * (1+up ℚ i) = 1 := by
        have h₂ : up ℚ i * up ℚ i = 0 := by
          apply LinearMap.ext; intro f; funext s
          simp [up, shift_apply]
        rw [sub_mul, one_mul, mul_add, mul_one, h₂,add_zero,add_sub_cancel_right]
      intro x y heq
      apply hT
      have hxy := congrArg (1-up ℚ i : Module.End ℚ (Cube r → ℚ)) heq
      simp only [← Module.End.mul_apply, ← mul_assoc, h, one_mul] at hxy
      exact hxy
    intro j
    rw [mul_assoc, he j, ← mul_assoc, ← mul_assoc]
    by_cases hij : i=j
    · subst j; simp [hi, twisted_eq]
    have h₁ : Commute (1+up ℚ i) (down ℚ j) :=
      (Commute.one_left _).add_left (shift_comm _ _ _ _ _ hij)
    have h₂ : Commute (1+up ℚ i) (up ℚ j) :=
      (Commute.one_left _).add_left (shift_comm _ _ _ _ _ hij)
    have h₃ : Commute (1+up ℚ i) (twist j) :=
      (h₁.sub_right h₂).sub_right ((h₁.mul_right h₂).sub_right (h₂.mul_right h₁))
    by_cases hj : j ∈ S <;> simp [hj,Ne.symm hij,h₁.eq,h₃.eq]

theorem kernel_twisted (T : Module.End ℚ (Cube r → ℚ))
    (he : ∀ i, T * down ℚ i = twist i * T)
    (f : Cube r → ℚ) (hf : lower ℚ r f = 0) (s : Cube r) :
    lower ℚ r (T f) s - raiseOp ℚ r (T f) s = ((r:ℚ)-deg s) * T f s := by
  have h : T * lower ℚ r = lower ℚ r * T - raiseOp ℚ r * T -
      (lower ℚ r * raiseOp ℚ r - raiseOp ℚ r * lower ℚ r) * T := by
    have h₀ : lower ℚ r * raiseOp ℚ r - raiseOp ℚ r * lower ℚ r =
        ∑ i : Fin r, (down ℚ i * up ℚ i - up ℚ i * down ℚ i) := by
      unfold lower
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold raiseOp
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji =>
        sub_eq_zero.mpr (shift_comm ℚ _ _ _ _ (Ne.symm hji)).eq
    rw [h₀]
    unfold lower raiseOp
    simp only [Finset.mul_sum,Finset.sum_mul,he,twist,sub_mul,Finset.sum_sub_distrib]
  have hx := congrArg (fun g : Module.End ℚ (Cube r → ℚ) => g f s) h
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, hf, map_zero,
    Pi.zero_apply, shift_commutator] at hx
  exact sub_eq_zero.mp hx.symm

theorem deg_update (s : Cube r) (i : Fin r) (a : Bool × Bool) :
    deg (update s i a) + wt (s i) = deg s + wt a := by
  have h : ∑ j ∈ Finset.univ.erase i, wt (update s i a j) =
      ∑ j ∈ Finset.univ.erase i, wt (s j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  unfold deg
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), h, update_self,
    ← Finset.sum_erase_add _ (fun j => wt (s j)) (Finset.mem_univ i)]
  omega

def orient (s : Cube r) : ℚ := if deg s ≤ r then 1 else -1

def flipPair (i : Fin r) : Equiv.Perm (Cube r) :=
  let swapAt := fun (s : Cube r) => update s i (Equiv.swap (false,false) (true,true) (s i))
  have h : Involutive swapAt := by
    intro s
    simp [swapAt]
  ⟨swapAt,swapAt,h,h⟩

theorem shift_skew (i : Fin r) (f : Cube r → ℚ)
    (h : ∀ s, deg s = r ∨ deg s + 1 = r → f s = 0) :
    (fun s => orient s * f s) ⬝ᵥ (down ℚ i f) =
    (fun s => orient s * f s) ⬝ᵥ (up ℚ i f) := by
  apply Fintype.sum_equiv (flipPair i)
  intro s
  change orient s * f s * down ℚ i f s =
    orient (flipPair i s) * f (flipPair i s) * up ℚ i f (flipPair i s)
  have hflip : flipPair i s = update s i (Equiv.swap (false,false) (true,true) (s i)) := rfl
  rw [hflip]
  by_cases hs : s i = (false,false)
  · have hu := update_eq_self i s
    rw [hs] at hu
    simp only [down,up,shift_apply,hs,if_true,Equiv.swap_apply_left,update_self,
      update_idem,hu]
    have hdeg := deg_update s i (true,true)
    simp [hs,wt] at hdeg
    by_cases hmid : deg s = r ∨ deg s+1 = r
    · simp [h s hmid]
    unfold orient
    split_ifs <;> first | omega | ring
  obtain ⟨a,b,he⟩ : ∃ a b, s i = (a,b) := ⟨_,_,rfl⟩
  cases a <;> cases b <;> simp [down,up,shift_apply,he,Equiv.swap_apply_def] at hs ⊢

theorem twisted_zero (f : Cube r → ℚ)
    (hf : ∀ s, lower ℚ r f s - raiseOp ℚ r f s = ((r:ℚ)-deg s) * f s)
    (h : ∀ s, deg s = r ∨ deg s+1 = r → f s = 0) : f = 0 := by
  have hh : (fun s => orient s * f s) ⬝ᵥ (lower ℚ r f - raiseOp ℚ r f) = 0 := by
    unfold lower raiseOp
    rw [dotProduct_sub, LinearMap.sum_apply, LinearMap.sum_apply, dotProduct_sum,
      dotProduct_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => shift_skew i f h
  unfold dotProduct at hh
  simp only [Pi.sub_apply,hf] at hh
  have pos : ∀ s : Cube r, orient s * f s * (((r:ℚ)-deg s)*f s) =
      |(r:ℚ)-deg s| * (f s)^2 := by
    intro s
    unfold orient
    split
    · next he =>
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he))]
        ring
    · next he =>
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (lt_of_not_ge he).le))]
        ring
  simp only [pos] at hh
  funext s
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hh s
    (Finset.mem_univ _)
  rcases mul_eq_zero.mp hz with hd | hd
  · exact h s (Or.inl (by exact_mod_cast (sub_eq_zero.mp (abs_eq_zero.mp hd)).symm))
  · exact sq_eq_zero_iff.mp hd

def Centre (r : ℕ) := {s : Cube r // deg s = r ∨ deg s+1 = r}
instance (r : ℕ) : Fintype (Centre r) := by unfold Centre; infer_instance

theorem lower_nullity (r : ℕ) :
    finrank ℚ ↥(ker (lower ℚ r)) ≤ Fintype.card (Centre r) := by
  obtain ⟨T,hT,he⟩ := conjugator (Finset.univ : Finset (Fin r))
  simp only [Finset.mem_univ,if_true] at he
  let L := (LinearMap.funLeft ℚ ℚ (fun s : Centre r => s.val)).comp
    (T.comp (ker (lower ℚ r)).subtype)
  rw [← Module.finrank_pi ℚ]
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  refine (injective_iff_map_eq_zero L).mpr ?_
  intro x h
  apply Subtype.ext
  apply hT
  change T (x:Cube r → ℚ) = T 0
  rw [map_zero]
  exact twisted_zero _ (kernel_twisted T he x x.property) fun s hs =>
    congrFun h (⟨s,hs⟩ : Centre r)

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap
variable {r : ℕ}

abbrev Point (r : ℕ) := Fin r × Bool

def face (s : Cube r) : Finset (Point r) :=
  Finset.univ.filter fun p => (if p.2 then (s p.1).2 else (s p.1).1) = true

theorem face_inj : Function.Injective (face (r := r)) := by
  intro s t h
  funext i
  have h₁ : (i,false) ∈ face s ↔ (i,false) ∈ face t := by rw [h]
  have h₂ : (i,true) ∈ face s ↔ (i,true) ∈ face t := by rw [h]
  simp [face] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem face_card (s : Cube r) : (face s).card = deg s := by
  unfold face deg
  rw [Finset.card_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  obtain ⟨a,b,h⟩ : ∃ a b, s i = (a,b) := ⟨_,_,rfl⟩
  cases a <;> cases b <;> simp [h,wt]

theorem centre_le (r : ℕ) : Fintype.card (Centre r) ≤ 2 * Nat.centralBinom r := by
  let F (j : ℕ) := (Finset.univ : Finset (Point r)).powersetCard j
  have hF : ∀ j, (F j).card ≤ Nat.centralBinom r := by
    intro j
    simp only [F,Finset.card_powersetCard,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool,mul_comm r]
    exact Nat.choose_le_centralBinom j r
  have hmem : ∀ s : Centre r, face s.val ∈ F r ∪ F (r-1) := by
    intro s
    have h := s.property
    simp only [Finset.mem_union,F,Finset.mem_powersetCard,Finset.subset_univ,
      true_and,face_card]
    omega
  let g : Centre r → ↥(F r ∪ F (r-1)) := fun s => ⟨_, hmem s⟩
  have hg : Function.Injective g := by
    intro s t he
    exact Subtype.ext (face_inj (congrArg (fun u : ↥(F r ∪ F (r-1)) => u.val) he))
  apply (Fintype.card_le_of_injective g hg).trans
  rw [Fintype.card_coe,two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hF _) (hF _))

theorem cube_card (r : ℕ) : Fintype.card (Cube r) = 4^r := by
  simp [Cube,Fintype.card_prod]

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem excess_nullity (C : ℕ) :
    ∃ (P : Finset Nat.Primes) (r : ℕ), 3 ≤ r ∧
      C*4^r + P.card * finrank ℚ ↥(ker (lower ℚ r)) <
      ∑ p ∈ P, finrank (ZMod p.val) ↥(ker (lower (ZMod p.val) r)) := by
  obtain ⟨P,r,hr,h⟩ := prime_budget C
  refine ⟨P,r,hr,h _ _ ((lower_nullity r).trans (centre_le r)) ?_⟩
  intro p _
  simpa only [Module.finrank_pi,cube_card] using
    nilpotent_nullity (lower (ZMod p.val) r) p.val (lower_pow_zero _ _)

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function

variable {r : ℕ}

def before (s : Cube r) (i : Fin r) : ℕ :=
  ∑ j, if j < i then wt (s j) else 0

def oddCount (s : Cube r) : ℕ :=
  ∑ i, if s i = (true,false) then 1 else 0

def inc (s : Cube r) (i : Fin r) := update s i ((s i).2,true)

theorem update_sum (s : Cube r) (i : Fin r) (a : Bool × Bool)
    (w : Fin r → Bool × Bool → ℕ) :
    (∑ j, w j (update s i a j)) + w i (s i) = (∑ j, w j (s j)) + w i a := by
  have h : ∑ j ∈ Finset.univ.erase i, w j (update s i a j) =
      ∑ j ∈ Finset.univ.erase i, w j (s j) :=
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), h, update_self,
    ← Finset.sum_erase_add _ (fun j => w j (s j)) (Finset.mem_univ i)]
  omega

theorem before_inc (s : Cube r) (i j : Fin r) (h : (s i).1 = false) :
    before (inc s i) j = before s j + if i < j then 1 else 0 := by
  have he := update_sum s i ((s i).2,true) (fun k a => if k < j then wt a else 0)
  unfold before inc
  by_cases hij : i < j <;> simp only [hij, ↓reduceIte,wt,h,Bool.toNat_false,
    Bool.toNat_true] at he ⊢ <;> omega

theorem inc_deg (s : Cube r) (i : Fin r) (h : (s i).1 = false) :
    deg (inc s i) = deg s + 1 := by
  have he := deg_update s i ((s i).2,true)
  simp only [wt,h,Bool.toNat_false,Bool.toNat_true] at he
  unfold inc
  omega

theorem inc_odd (s : Cube r) (i : Fin r) (h : (s i).1 = false) :
    oddCount (inc s i) = oddCount s := by
  have he := update_sum s i ((s i).2,true) (fun _ a => if a=(true,false) then 1 else 0)
  have ht : s i ≠ (true,false) := by intro heq; simp [heq] at h
  simp only [if_neg (show ((s i).2,true) ≠ (true,false) by simp),if_neg ht,add_zero] at he
  exact he

variable (R : Type) [Field R]

def step (i : Fin r) : Module.End R (Cube r → R) where
  toFun f s := if (s i).1 = false then (-1:R) ^ before s i * f (inc s i) else 0
  map_add' f g := by ext s; split_ifs <;> simp [*,mul_add]
  map_smul' c f := by ext s; split_ifs <;> simp [*,mul_left_comm]

theorem step_app (i : Fin r) (f : Cube r → R) (s : Cube r) :
    step R i f s = if (s i).1 = false then (-1:R)^before s i * f (inc s i) else 0 := rfl

theorem square_step (i : Fin r) : step R i * step R i = down R i := by
  apply LinearMap.ext; intro f; funext s
  simp only [Module.End.mul_apply,step_app,down,shift_apply]
  obtain ⟨a,b,hs⟩ : ∃ a b, s i = (a,b) := ⟨_,_,rfl⟩
  cases a <;> cases b <;> try simp [hs,inc]
  have he := before_inc s i i (by simp [hs])
  simp [hs,inc] at he
  rw [he,← mul_assoc,← mul_pow]
  simp

theorem anti_step {i j : Fin r} (h : i < j) :
    step R i * step R j = -(step R j * step R i) := by
  apply LinearMap.ext; intro f; funext s
  have hij : inc s i j = s j := update_of_ne h.ne' _ _
  have hji : inc s j i = s i := update_of_ne h.ne _ _
  have hc : inc (inc s i) j = inc (inc s j) i := by
    unfold inc
    rw [update_of_ne h.ne',update_of_ne h.ne,update_comm h.ne]
  simp only [Module.End.mul_apply,LinearMap.neg_apply,Pi.neg_apply,step_app,hij,hji,hc]
  by_cases hi : (s i).1 = false <;> by_cases hj : (s j).1 = false <;>
    simp [hi,hj]
  simp [before_inc s i j hi,before_inc s j i hj,h,not_lt.mpr h.le,pow_succ]
  ring

def cutBoundary (r : ℕ) := ∑ i : Fin r, step R i

theorem cut_square : cutBoundary R r * cutBoundary R r = lower R r := by
  classical
  have h : ∑ i : Fin r, ∑ j : Fin r, (if i < j then step R i * step R j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, (if j < i then step R j * step R i else 0) :=
    Finset.sum_comm
  unfold cutBoundary lower
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  have he : ∀ i j : Fin r, step R i * step R j =
      (if i < j then step R i * step R j else 0) -
      (if j < i then step R j * step R i else 0) + (if j=i then down R i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij,hij.ne',not_lt.mpr hij.le]
    · subst j; simp [square_step]
    · simp [hij,hij.ne,not_lt.mpr hij.le,anti_step R hij]
  conv_lhs =>
    arg 2; ext i
    arg 2; ext j
    rw [he i j]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,h,sub_self,zero_add]
  simp

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function
variable (R : Type) [Field R] {r : ℕ}

abbrev Big (r : ℕ) := Bool × Cube r

def schur (r : ℕ) : Module.End R (Big r → R) where
  toFun f t := if t.1 then -cutBoundary R r (fun x => f (true,x)) t.2
    else cutBoundary R r (fun x => f (false,x)) t.2 + f (true,t.2)
  map_add' f g := by
    funext t
    have h (b : Bool) : (fun x => (f+g) (b,x)) =
        (fun x => f (b,x)) + (fun x => g (b,x)) := rfl
    rw [h,h,map_add,map_add]
    simp only [Pi.add_apply]
    split <;> abel
  map_smul' c f := by
    funext t
    have h (b : Bool) : (fun x => (c • f) (b,x)) = c • (fun x => f (b,x)) := rfl
    rw [h,h,map_smul,map_smul]
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp [mul_add]

theorem schur_apply_no (f : Big r → R) (s : Cube r) :
    schur R r f (false,s) = cutBoundary R r (fun x => f (false,x)) s + f (true,s) := rfl

theorem schur_apply_yes (f : Big r → R) (s : Cube r) :
    schur R r f (true,s) = -cutBoundary R r (fun x => f (true,x)) s := rfl

theorem schur_nullity (r : ℕ) :
    finrank R ↥(ker (schur R r)) = finrank R ↥(ker (lower R r)) := by
  have he (f : ker (schur R r)) :
      (fun x => f.val (true,x)) = -(cutBoundary R r (fun x => f.val (false,x))) := by
    funext x
    have h := congrFun (mem_ker.mp f.property) (false,x)
    rw [schur_apply_no,Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  let g : ker (schur R r) →ₗ[R] ker (lower R r) :=
    { toFun := fun f => ⟨fun x => f.val (false,x),by
        rw [mem_ker,← cut_square]
        funext x
        have h := congrFun (mem_ker.mp f.property) (true,x)
        rw [schur_apply_yes,he f,map_neg,Pi.neg_apply,neg_neg] at h
        exact h⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hg : Bijective g := by
    constructor
    · intro f h e
      have hno : (fun x => f.val (false,x)) = (fun x => h.val (false,x)) :=
        congrArg (fun z : ker (lower R r) => z.val) e
      apply Subtype.ext
      funext ⟨b,x⟩
      cases b
      · exact congrFun hno x
      · have hyes : (fun t => f.val (true,t)) = (fun t => h.val (true,t)) := by rw [he f,he h,hno]
        exact congrFun hyes x
    · intro f
      let F : Big r → R := fun t => if t.1 then -(cutBoundary R r f.val t.2) else f.val t.2
      have hF : F ∈ ker (schur R r) := by
        rw [mem_ker]
        funext ⟨b,x⟩
        cases b
        · simp [F,schur_apply_no]
        · rw [schur_apply_yes]
          have hx : (fun x => F (true,x)) = -(cutBoundary R r f.val) := rfl
          rw [hx,map_neg,Pi.neg_apply,neg_neg,← Module.End.mul_apply,cut_square,
            mem_ker.mp f.property]
          rfl
      exact ⟨⟨F,hF⟩,rfl⟩
  exact (LinearEquiv.ofBijective g hg).finrank_eq
end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function
variable {R I J K : Type} [Field R] [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

def slice (A : Matrix I J R) (ρ : I → K) (σ : J → K) (k : K) :
    Matrix {i // ρ i = k} {j // σ j = k} R :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype I] [Fintype K] in
theorem slice_row (A : Matrix I J R) (ρ : I → K) (σ : J → K)
    (hs : ∀ i j, σ j ≠ ρ i → A i j = 0) (f : J → R) (k : K)
    (i : {i // ρ i = k}) :
    A.mulVec f i = (slice A ρ σ k).mulVec (fun j => f j.val) i := by
  rw [Matrix.mulVec,dotProduct,← Fintype.sum_subtype_add_sum_subtype (fun j => σ j = k)]
  have hz : ∑ j : {j // ¬σ j = k}, A i.val j.val * f j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hs _ _ (by rw [i.property]; exact j.property),zero_mul]
  rw [hz,add_zero]
  rfl

omit [Fintype I] in
theorem nullity_split (A : Matrix I J R) (ρ : I → K) (σ : J → K)
    (hs : ∀ i j, σ j ≠ ρ i → A i j = 0) :
    finrank R ↥(ker A.mulVecLin) =
    ∑ k : K, finrank R ↥(ker (slice A ρ σ k).mulVecLin) := by
  let g : ker A.mulVecLin →ₗ[R] ((k : K) → ker (slice A ρ σ k).mulVecLin) :=
    { toFun := fun f k => ⟨fun j => f.val j.val, by
        rw [mem_ker]
        funext i
        rw [Matrix.mulVecLin_apply,← slice_row A ρ σ hs f.val k i]
        exact congrFun (mem_ker.mp f.property) i.val⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hg : Bijective g := by
    constructor
    · intro f h e
      apply Subtype.ext
      funext j
      exact congrArg (fun u : ker (slice A ρ σ (σ j)).mulVecLin => u.val ⟨j,rfl⟩)
        (congrFun e (σ j))
    · intro y
      let x : J → R := fun j => (y (σ j)).val ⟨j,rfl⟩
      have hx (k : K) : (fun j : {j // σ j = k} => x j.val) = (y k).val := by
        funext ⟨j,hj⟩
        subst k
        rfl
      have hk : x ∈ ker A.mulVecLin := by
        rw [mem_ker]
        funext i
        have he := slice_row A ρ σ hs x (ρ i) ⟨i,rfl⟩
        rw [hx] at he
        exact he.trans (congrFun (mem_ker.mp (y (ρ i)).property) ⟨i,rfl⟩)
      exact ⟨⟨x,hk⟩,funext fun k => Subtype.ext (hx k)⟩
  rw [(LinearEquiv.ofBijective g hg).finrank_eq, Module.finrank_pi_fintype]

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function
variable {r : ℕ}

abbrev Grade (r : ℕ) := Fin (2*r+3) × Fin 2
def grade (b : Bool) (x : Big r) : Grade r :=
  (⟨deg x.2 + x.1.toNat + b.toNat, by
    have h := Finset.card_le_univ (face x.2)
    rw [face_card, Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    have h₁ : x.1.toNat ≤ 1 := by cases x.1 <;> simp
    have h₂ : b.toNat ≤ 1 := by cases b <;> simp
    omega⟩, ⟨oddCount x.2 % 2, by omega⟩)

def array (R : Type) [Field R] (r : ℕ) : Matrix (Big r) (Big r) R :=
  LinearMap.toMatrix' (schur R r)

variable (R : Type) [Field R]

theorem array_mulVec (r : ℕ) : (array R r).mulVecLin = schur R r := by
  change Matrix.toLin' (LinearMap.toMatrix' (schur R r)) = _
  simp

theorem array_entry (x y : Big r) :
    array R r x y = schur R r (Pi.single y (1:R)) x := by
  rw [array,LinearMap.toMatrix'_apply]

def part (s : Cube r) (b : Bool) (y : Big r) : R :=
  ∑ i : Fin r, if (s i).1 = false ∧ (b,inc s i) = y then (-1:R)^before s i else 0

theorem part_eq (s : Cube r) (b : Bool) (y : Big r) :
    cutBoundary R r (fun x => (Pi.single y (1:R) : Big r → R) (b,x)) s = part R s b y := by
  rw [cutBoundary,LinearMap.sum_apply,Finset.sum_apply,part]
  apply Finset.sum_congr rfl
  intro i _
  rw [step_app,Pi.single_apply]
  by_cases hi : (s i).1 = false <;> by_cases hb : (b,inc s i) = y <;> simp [hi,hb]

theorem array_no (s : Cube r) (y : Big r) :
    array R r (false,s) y = part R s false y + (if (true,s)=y then 1 else 0) := by
  rw [array_entry,schur_apply_no,part_eq,Pi.single_apply]

theorem array_yes (s : Cube r) (y : Big r) :
    array R r (true,s) y = -part R s true y := by
  rw [array_entry,schur_apply_yes,part_eq]

theorem grade_inc (b : Bool) (s : Cube r) (i : Fin r) (h : (s i).1 = false) :
    grade false (b,inc s i) = grade true (b,s) := by
  apply Prod.ext <;> apply Fin.ext <;> simp [grade,inc_deg s i h,inc_odd s i h]; omega

theorem part_zero (b : Bool) (s : Cube r) (y : Big r)
    (h : grade false y ≠ grade true (b,s)) : part R s b y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨hi,rfl⟩
  exact h (grade_inc _ _ _ hi)

theorem graded (x y : Big r) (h : grade false y ≠ grade true x) :
    array R r x y = 0 := by
  rcases x with ⟨b,s⟩
  cases b
  · rw [array_no,part_zero _ _ _ _ h,zero_add,if_neg]
    rintro rfl
    exact h (by apply Prod.ext <;> apply Fin.ext <;> simp [grade])
  · rw [array_yes,part_zero _ _ _ _ h,neg_zero]

def sector (k : Grade r) := slice (array R r) (grade true) (grade false) k
noncomputable def nullDim (k : Grade r) := finrank R ↥(ker (sector R k).mulVecLin)

theorem sum_nullDim (r : ℕ) :
    ∑ k : Grade r, nullDim R k = finrank R ↥(ker (lower R r)) := by
  unfold nullDim sector
  rw [← nullity_split _ _ _ (graded R),array_mulVec,schur_nullity]
end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function

section
variable {I J R : Type} [Field R] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem basis_cols (A : Matrix I J R) :
    ∃ c : Fin A.rank ↪ J, (A.submatrix _root_.id c).rank = A.rank := by
  classical
  obtain ⟨S,g,hg,he,hind⟩ := exists_linearIndependent' R A.col
  let := Fintype.ofInjective g hg
  have hcard : Fintype.card S = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,← he,finrank_span_eq_card hind]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨g ∘ e, hg.comp e.injective⟩,?_⟩
  have hcol : (A.submatrix _root_.id (g ∘ e)).col = (A.col ∘ g) ∘ e := rfl
  change (A.submatrix _root_.id (g ∘ e)).rank = _
  rw [Matrix.rank_eq_finrank_span_cols,hcol,
    finrank_span_eq_card (hind.comp _ e.injective),Fintype.card_fin]

theorem full_minor (A : Matrix I J R) :
    ∃ (a : Fin A.rank ↪ I) (b : Fin A.rank ↪ J),
      (A.submatrix a b).rank = A.rank := by
  obtain ⟨b,hb⟩ := basis_cols A
  have hr := ((A.submatrix _root_.id b).rank_transpose).trans hb
  have aux : ∀ (M : Matrix (Fin A.rank) I R) (n : ℕ), M.rank = n →
      ∃ a : Fin n ↪ I, (M.submatrix _root_.id a).rank = n := by
    intro M n h
    subst n
    exact basis_cols M
  obtain ⟨a,ha⟩ := aux _ _ hr
  refine ⟨a,b,?_⟩
  rw [← Matrix.rank_transpose]
  exact ha

omit [Fintype I] in
theorem row_rank_nullity (A : Matrix I J R) :
    A.rank + finrank R ↥(ker A.mulVecLin) = Fintype.card J := by
  simpa only [Matrix.rank,Module.finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

end

variable {r : ℕ}

def budget (k : Grade r) := (2*r+6).choose (k.1.val+3) + (2*r+6).choose (k.1.val+4)

theorem budget_one (r t : ℕ) (ht : t ≤ 4) : (∑ k : Grade r, (2*r+6).choose (k.1.val+t)) ≤ 128*4^r := by
  let n := 2*r+6
  have h : ∑ j ∈ Finset.range (2*r+3), n.choose (j+t) ≤ 2^n := by
    let S := (Finset.range (2*r+3)).image (fun j => j+t)
    have hs : S ⊆ Finset.range (n+1) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      apply Finset.mem_range.mpr
      have := Finset.mem_range.mp hj
      unfold n
      omega
    have hf : ∑ j ∈ S, n.choose j ≤ 2^n := by
      rw [← Nat.sum_range_choose]
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    unfold S at hf
    rw [Finset.sum_image (by intro x _ y _ he; simpa using he)] at hf
    exact hf
  rw [← Fin.sum_univ_eq_sum_range (fun j => n.choose (j+t))] at h
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum]
  apply (Nat.mul_le_mul_left 2 h).trans
  unfold n
  rw [pow_add,pow_mul]
  ring_nf
  exact le_rfl

theorem budget_sum (r : ℕ) : (∑ k : Grade r, budget k) ≤ 256*4^r := by
  unfold budget
  rw [Finset.sum_add_distrib]
  have h := Nat.add_le_add (budget_one r 3 (by decide)) (budget_one r 4 (by decide))
  exact h.trans (by omega)

local instance primeFactE (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem sector_exists :
    ∃ (P : Finset Nat.Primes) (r : ℕ) (k : Grade r),
      budget k + P.card * nullDim ℚ k < ∑ p ∈ P, nullDim (ZMod p.val) k := by
  obtain ⟨P,r,_,he⟩ := excess_nullity 256
  have ht : ∑ k : Grade r, (budget k + P.card * nullDim ℚ k) <
      ∑ k : Grade r, ∑ p ∈ P, nullDim (ZMod p.val) k := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_nullDim,Finset.sum_comm]
    simp only [sum_nullDim]
    exact lt_of_le_of_lt (Nat.add_le_add_right (budget_sum r) _) he
  obtain ⟨k,_,hk⟩ := Finset.exists_lt_of_sum_lt ht
  exact ⟨P,r,k,hk⟩

theorem sector_minor :
    ∃ (P : Finset Nat.Primes) (r : ℕ) (k : Grade r)
      (n : ℕ) (a : Fin n ↪ {x // grade true x = k})
      (b : Fin n ↪ {x // grade false x = k}),
      ((sector ℚ k).submatrix a b).rank = n ∧
      budget k < ∑ p ∈ P, (n - ((sector (ZMod p.val) k).submatrix a b).rank) := by
  obtain ⟨P,r,k,h⟩ := sector_exists
  obtain ⟨a,b,hab⟩ := full_minor (sector ℚ k)
  refine ⟨P,r,k,_,a,b,hab,?_⟩
  have hg : ∑ p ∈ P, nullDim (ZMod p.val) k ≤ ∑ p ∈ P, (nullDim ℚ k +
      ((sector ℚ k).rank - ((sector (ZMod p.val) k).submatrix a b).rank)) := by
    apply Finset.sum_le_sum
    intro p _
    have h₁ := row_rank_nullity (sector ℚ k)
    have h₂ := row_rank_nullity (sector (ZMod p.val) k)
    have h₃ := Matrix.rank_submatrix_le (sector (ZMod p.val) k) a b
    unfold nullDim
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hg
  omega

end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function
variable {r : ℕ}

def number (p : Point r) := 5 + 2*p.1.val + p.2.toNat

theorem number_inj : Injective (number (r:=r)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  unfold number at h
  cases a <;> cases b <;> simp at h ⊢ <;> omega

def coded (x : Big r) : Finset ℕ :=
  Finset.range (4+x.1.toNat) ∪ (face x.2).image number

theorem bool_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

theorem mem_coded (x : Big r) (p : Point r) : number p ∈ coded x ↔ p ∈ face x.2 := by
  have h : ¬number p < 4 + x.1.toNat := by
    unfold number
    have := bool_le x.1
    omega
  rw [coded,Finset.mem_union,Finset.mem_range]
  simp [h, Finset.mem_image,number_inj.eq_iff]

theorem coded_four (x : Big r) : 4 ∈ coded x ↔ x.1 = true := by
  have h : 4 ∉ (face x.2).image number := by
    intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    unfold number at hp
    omega
  rcases x with ⟨b,s⟩
  cases b <;> simp [coded,h] at *

theorem coded_inj : Injective (coded (r:=r)) := by
  intro x y h
  apply Prod.ext
  · have he : x.1 = true ↔ y.1 = true := by rw [← coded_four, ← coded_four,h]
    simpa using he
  · apply face_inj
    ext p
    rw [← mem_coded x,← mem_coded y,h]

theorem coded_disj (x : Big r) :
    Disjoint (Finset.range (4+x.1.toNat)) ((face x.2).image number) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  have h := Finset.mem_range.mp ha
  unfold number at h
  have := bool_le x.1
  omega

theorem coded_card (x : Big r) :
    (coded x).card = 4 + x.1.toNat + deg x.2 := by
  rw [coded, Finset.card_union_of_disjoint (coded_disj x),
    Finset.card_range,Finset.card_image_of_injective _ number_inj, face_card]

theorem coded_sub (x : Big r) : coded x ⊆ Finset.range (2*r+5) := by
  intro a h
  apply Finset.mem_range.mpr
  rcases Finset.mem_union.mp h with ha | ha
  · have := Finset.mem_range.mp ha
    have h₁ := bool_le x.1
    omega
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
  unfold number
  have := bool_le p.2
  omega

theorem new_vertex (b : Bool) (s : Cube r) (i : Fin r) (h : (s i).1 = false) :
    number (i,!(s i).2) ∉ coded (b,s) ∧
    coded (b,inc s i) = insert (number (i,!(s i).2)) (coded (b,s)) := by
  have hf : face (inc s i) = insert (i,!(s i).2) (face s) := by
    ext ⟨j,c⟩
    by_cases hij : j=i
    · subst j
      cases c <;> cases hs : (s i).2 <;> simp [face,inc,hs,h]
    · simp [face,inc,hij]
  constructor
  · rw [mem_coded]
    cases hs : (s i).2 <;> simp [face,h,hs]
  · simp only [coded,hf, Finset.image_insert, Finset.union_insert]

theorem add_z (s : Cube r) :
    4 ∉ coded (false,s) ∧ coded (true,s) = insert 4 (coded (false,s)) := by
  constructor
  · simp [coded_four]
  · simp only [coded,Bool.toNat_true,Bool.toNat_false,add_zero,
      Finset.range_add_one,Finset.insert_union]

def put (s : Cube r) (i : Fin r) (c : Bool) :=
  update s i (if c then ((s i).1,true) else (true,(s i).2))

theorem put_eq (b : Bool) (s : Cube r) (i : Fin r) (c : Bool) :
    coded (b,put s i c) = insert (number (i,c)) (coded (b,s)) := by
  have hf : face (put s i c) = insert (i,c) (face s) := by
    ext ⟨j,d⟩
    by_cases hij : j=i
    · subst j
      cases c <;> cases d <;> simp [face,put]
    · simp [face,put,hij]
  simp only [coded,hf,Finset.image_insert,Finset.union_insert]

theorem put_odd (b : Bool) (s : Cube r) (i : Fin r) (c : Bool)
    (h : number (i,c) ∉ coded (b,s)) (he : oddCount (put s i c) % 2 = oddCount s % 2) :
    (s i).1 = false ∧ put s i c = inc s i := by
  have hu := update_sum s i (if c then ((s i).1,true) else (true,(s i).2))
    (fun _ a => if a=(true,false) then 1 else 0)
  change oddCount (put s i c) + (if s i = (true,false) then 1 else 0) =
    oddCount s + (if (if c then ((s i).1,true) else (true,(s i).2)) = (true,false)
      then 1 else 0) at hu
  rw [mem_coded] at h
  obtain ⟨a,d,hs⟩ : ∃ a d, s i = (a,d) := ⟨_,_,rfl⟩
  cases a <;> cases d <;> cases c <;>
    simp only [hs,Prod.mk.injEq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false,and_true] at hu <;>
    first | omega | simp [face,put,inc,hs] at h ⊢

theorem coded_insert {x y : Big r} {v : ℕ} (h : v ∉ coded x)
    (he : coded y = insert v (coded x)) (hg : grade false y = grade true x) :
    (x.1 = false ∧ y = (true,x.2)) ∨
      ∃ i, (x.2 i).1 = false ∧ y = (x.1,inc x.2 i) := by
  have hmem : v ∈ coded y := by rw [he]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_union.mp hmem with hv | hv
  · have hv1 := Finset.mem_range.mp hv
    have hv2 : ¬ v < 4+x.1.toNat := fun ht => h (Finset.mem_union_left _ (Finset.mem_range.mpr ht))
    have := bool_le y.1
    have hv4 : v = 4 := by omega
    subst v
    rcases x with ⟨b,s⟩
    cases b
    · exact Or.inl ⟨rfl,coded_inj (he.trans (add_z s).2.symm)⟩
    · simp at hv2
  · obtain ⟨⟨i,c⟩,_,rfl⟩ := Finset.mem_image.mp hv
    have hy : y=(x.1,put x.2 i c) := coded_inj (he.trans (put_eq x.1 x.2 i c).symm)
    subst y
    have ho : oddCount (put x.2 i c) % 2 = oddCount x.2 % 2 :=
      congrArg (fun k : Grade r => k.2.val) hg
    obtain ⟨ha,hb⟩ := put_odd x.1 x.2 i c h ho
    exact Or.inr ⟨i,ha,by rw [hb]⟩

theorem prefix_old (b : Bool) (s : Cube r) (i : Fin r) (h : (s i).1 = false) :
    ((coded (b,s)).filter (· < number (i,!(s i).2))).card = 4+b.toNat+before s i := by
  let p := (i,!(s i).2)
  have h₁ : (Finset.range (4+b.toNat)).filter (· < number p) = Finset.range (4+b.toNat) := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have := bool_le b
    have hx' := Finset.mem_range.mp hx
    unfold number
    omega
  have h₂ : ((face s).filter (fun q => number q < number p)) =
      ((face s).filter (fun q => q.1 < i)) := by
    ext ⟨j,c⟩
    rw [Finset.mem_filter,Finset.mem_filter]
    by_cases hj : j=i
    · subst j
      cases c <;> cases hs : (s i).2 <;> simp [face,h,hs,p,number]
    · have := bool_le c
      have := bool_le (!(s i).2)
      apply and_congr_right; intro _
      simp only [number,p]
      omega
  have h₃ : ((face s).filter (fun q => q.1 < i)).card = before s i := by
    rw [face,Finset.filter_filter,Finset.card_filter,Fintype.sum_prod_type,before]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    obtain ⟨a,d,hs⟩ : ∃ a d, s j = (a,d) := ⟨_,_,rfl⟩
    cases a <;> cases d <;> by_cases hji : j < i <;> simp [hji,hs,wt]
  have hd := coded_disj (b,s)
  change ((Finset.range (4+b.toNat) ∪ (face s).image number).filter (· < number p)).card = _
  rw [Finset.filter_union,h₁,Finset.card_union_of_disjoint
    (hd.mono_right (Finset.filter_subset _ _)),Finset.card_range,
    Finset.filter_image,Finset.card_image_of_injective _ number_inj,h₂,h₃]

theorem prefix_z (s : Cube r) : ((coded (false,s)).filter (· < 4)).card = 4 := by
  have he : (coded (false,s)).filter (· < 4) = Finset.range 4 := by
    ext v
    rw [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
    intro h
    apply Finset.mem_union_left
    simpa using h
  rw [he,Finset.card_range]
end OMA.Aux_S_mo_364725
namespace OMA.Aux_S_mo_364725
open Module LinearMap Function
variable {r : ℕ}
variable (R : Type) [Field R]

def incCoef (s t : Finset ℕ) : R :=
  ∑ v ∈ t \ s, if insert v s = t then (-1:R) ^ (s.filter (· < v)).card else 0

theorem incCoef_insert (s : Finset ℕ) (v : ℕ) (h : v ∉ s) :
    incCoef R s (insert v s) = (-1:R)^(s.filter (· < v)).card := by
  simp [incCoef,Finset.insert_sdiff_of_notMem _ h]

theorem part_inc (s : Cube r) (b : Bool) (i : Fin r) (hi : (s i).1 = false) :
    part R s b (b,inc s i) = (-1:R)^before s i := by
  unfold part
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [hi]
  intro j _ hji
  apply if_neg
  rintro ⟨hj,he⟩
  have heq := congrArg (fun y : Big r => coded y) he
  rw [(new_vertex _ _ _ hj).2,(new_vertex _ _ _ hi).2,
    Finset.insert_inj (new_vertex _ _ _ hj).1] at heq
  exact hji (congrArg Prod.fst (number_inj heq))

theorem array_coded (x y : Big r) (hg : grade false y = grade true x) :
    array R r x y = incCoef R (coded x) (coded y) := by
  by_cases hv : ∃ v, v ∉ coded x ∧ coded y = insert v (coded x)
  · obtain ⟨v,hv,he⟩ := hv
    rcases coded_insert hv he hg with ⟨hb,hy⟩ | ⟨i,hi,hy⟩
    · rcases x with ⟨b,s⟩
      change b = false at hb
      subst b
      subst y
      change array R r (false,s) (true,s) = incCoef R (coded (false,s)) (coded (true,s))
      rw [array_no,(add_z s).2,incCoef_insert _ _ _ (add_z s).1,prefix_z]
      simp [part]; ring
    · rcases x with ⟨b,s⟩
      change (s i).1 = false at hi
      change y = (b,inc s i) at hy
      subst y
      rw [(new_vertex _ _ _ hi).2,incCoef_insert _ _ _ (new_vertex _ _ _ hi).1,
        prefix_old _ _ _ hi,pow_add]
      cases b
      · rw [array_no,part_inc _ _ _ _ hi]
        simp; ring
      · rw [array_yes,part_inc _ _ _ _ hi]
        simp; ring
  · have hr : incCoef R (coded x) (coded y) = 0 := by
      apply Finset.sum_eq_zero
      intro v hm
      exact if_neg (fun he => hv ⟨v,(Finset.mem_sdiff.mp hm).2,he.symm⟩)
    rw [hr]
    rcases x with ⟨b,s⟩
    have h₁ : part R s b y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      rintro ⟨h,rfl⟩
      exact hv ⟨_,new_vertex b s i h⟩
    cases b
    · rw [array_no,h₁,zero_add,if_neg]
      rintro rfl
      exact hv ⟨_,add_z s⟩
    · rw [array_yes,h₁,neg_zero]

def boundaryMinor {n : ℕ} (a b : Fin n → Finset ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => incCoef R (a i) (b j))

local instance primeFactM (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem large_losses :
    ∃ (P : Finset Nat.Primes) (m d n : ℕ) (a b : Fin n ↪ Finset ℕ),
      3 ≤ d ∧ (∀ i, a i ⊆ Finset.range m ∧ (a i).card = d) ∧
      (∀ i, b i ⊆ Finset.range m ∧ (b i).card = d+1) ∧
      (boundaryMinor ℚ a b).rank = n ∧
      (m+1).choose d + (m+1).choose (d+1) < ∑ p ∈ P, (n - (boundaryMinor (ZMod p.val) a b).rank) := by
  obtain ⟨P,r,k,n,a,b,he,hp⟩ := sector_minor
  let A : Fin n ↪ Finset ℕ :=
    ⟨fun i => coded (a i).val, coded_inj.comp (Subtype.val_injective.comp a.injective)⟩
  let B : Fin n ↪ Finset ℕ :=
    ⟨fun i => coded (b i).val, coded_inj.comp (Subtype.val_injective.comp b.injective)⟩
  have hm (S : Type) [Field S] : (sector S k).submatrix a b = boundaryMinor S A B := by
    ext i j
    exact array_coded S _ _ ((b j).property.trans (a i).property.symm)
  refine ⟨P,2*r+5,k.1.val+3,n,A,B,by omega,?_,?_,?_,?_⟩
  · intro i
    refine ⟨coded_sub _,?_⟩
    change (coded (a i).val).card = _
    rw [coded_card]
    have h := congrArg (fun g : Grade r => g.1.val) (a i).property
    simp only [grade,Bool.toNat_true] at h
    omega
  · intro i
    refine ⟨coded_sub _,?_⟩
    change (coded (b i).val).card = _
    rw [coded_card]
    have h := congrArg (fun g : Grade r => g.1.val) (b i).property
    simp only [grade,Bool.toNat_false] at h
    omega
  · rw [← hm]; exact he
  · simp only [hm] at hp
    exact hp

end OMA.Aux_S_mo_364725

/-! ## 3. From independent attachments to a contradiction

Project cycles onto the chosen old rows. Every vector of residues is
attainable by coning an integral lift to the shared apex. Fill a detected
cycle in the putative spanning complex and keep just the faces private to
its prime. The boundary remains on the shared vertices and retains its
detected value. The count from Section 1 now contradicts Section 2.
-/
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
variable {m n : ℕ}

def liftRows (a : Fin n → F m) (p : ℕ) : Ch m →ₗ[ℤ] (Fin n → ZMod p) where
  toFun c i := (c (a i) : ZMod p)
  map_add' c d := by ext; simp
  map_smul' z c := by ext; simp [zsmul_eq_mul]

theorem detectors (p : ℕ) [Fact p.Prime] (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    ∃ f : (Fin n → ZMod p) →ₗ[ℤ] (Fin (n-M.rank) → ZMod p),
      Function.Surjective f ∧ ∀ x ∈ LinearMap.range M.mulVecLin, f x = 0 := by
  let L := LinearMap.range M.mulVecLin
  have hdim : Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ L) =
      Module.finrank (ZMod p) (Fin (n-M.rank) → ZMod p) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    have h := L.finrank_quotient_add_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at h
    change _ + M.rank = n at h
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨(e.toLinearMap.comp L.mkQ).restrictScalars ℤ,
    e.surjective.comp L.mkQ_surjective,?_⟩
  intro x hx
  have he : L.mkQ x = 0 := LinearMap.mem_ker.mp (by rw [L.ker_mkQ]; exact hx)
  change e (L.mkQ x) = 0
  rw [he,map_zero]

theorem boundary_cone_project {U : F m} {v : Fin m} (hv : v ∈ U)
    (d : ℕ) (a : Fin n ↪ F m) (ha : ∀ i, a i ⊆ U ∧ (a i).card = d ∧ v ∉ a i)
    (p : ℕ) (y : Fin n → ZMod p) :
    ∃ z, On (U.powersetCard d) z ∧ bd z = 0 ∧ liftRows a p z = y := by
  choose w hw using (fun i => ZMod.intCast_surjective (y i))
  let x : Ch m := fun s => ∑ i, if s=a i then w i else 0
  have hx : On (U.powersetCard d) x := by
    intro s hs
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    rintro rfl
    exact hs (Finset.mem_powersetCard.mpr ⟨(ha i).1,(ha i).2.1⟩)
  let z := bd (liftAt v x)
  have hz : z = x - liftAt v (bd x) := eq_sub_of_add_eq (cone_identity v x)
  refine ⟨z,?_,bd_bd _,?_⟩
  · rw [hz]
    apply hx.sub
    intro s hs
    rw [liftAt_apply]
    split
    · next hvs =>
      have h : bd x (s.erase v) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hx _ ?_,mul_zero]
        intro hm
        obtain ⟨hu,hd⟩ := Finset.mem_powersetCard.mp hm
        apply hs
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,
          Finset.card_erase_of_mem hvs] at hd
        have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨v,hvs⟩)
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_,by omega⟩
        have hi' : s.erase v ⊆ U := (Finset.subset_insert _ _).trans hu
        simpa [Finset.insert_erase hvs] using
          (Finset.insert_subset hv hi' : insert v (s.erase v) ⊆ U)
      rw [h,mul_zero]
    · rfl
  funext i
  change (z (a i) : ZMod p) = y i
  rw [hz,Pi.sub_apply,liftAt_apply,if_neg (ha i).2.2,sub_zero]
  simpa [x,a.injective.eq_iff] using hw i

theorem boundary_pure {d : ℕ} {x : Ch m} (h : Pure (d+1) x) : Pure d (bd x) := by
  rw [← grade_eq (d+1) h,grade_bd_succ]
  exact pure_grade _ _

theorem cut_support {U : F m} {X A : CX m} {d : ℕ}
    (hsep : ∀ s : F m, s.card = d → ¬ s ⊆ U →
      ∀ t ∈ A, s ⊆ t → ∀ w ∈ X, s ⊆ w → w ∈ A)
    (x : Ch m) (hx : On X x) (hg : Pure (d+1) x) (hb : On (U.powersetCard d) (bd x)) :
    On (U.powersetCard d) (bd (mask A x)) := by
  intro s hs
  by_contra hn
  have hcard := boundary_pure (hg.masked A) s hn
  have hu : ¬s ⊆ U := fun h => hs (Finset.mem_powersetCard.mpr ⟨h,hcard⟩)
  by_cases h : ∃ t ∈ A, s ⊆ t
  · obtain ⟨t,ht,hst⟩ := h
    apply hn
    rw [← hb s hs]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : insert i s ∈ X
    · rw [mask_apply,if_pos (hsep s hcard hu _ ht hst _ hi (Finset.subset_insert _ _))]
    simp [mask_apply,hx _ hi]
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  rw [mask_apply,if_neg (fun hi => h ⟨_,hi,Finset.subset_insert _ _⟩),mul_zero]

end OMA.Aux_S_mo_364725

namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
local instance primeFieldFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Data needed from the independent attachments. `m` counts the original vertices, `M` includes
the cone vertex, new private vertices and two unused vertices. Only the selected old coordinates
are observed. -/
structure Attached {n : ℕ} (P : Finset Nat.Primes) (m d : ℕ)
    (a b : Fin n ↪ Finset ℕ) where
  M : ℕ
  hm : d+3 ≤ M
  X : CX M
  hx : Closed X
  he : ExactC X
  u : Fin M
  v : Fin M
  w : Fin M
  hu : {u} ∈ X
  hv : ∀ s ∈ X, v ∉ s
  hw : ∀ s ∈ X, w ∉ s
  hne : w ≠ v
  U : F M
  hU : U.card = m+1
  apex : Fin M
  ha : apex ∈ U
  hsub : U.powersetCard d ⊆ X
  rows : Fin n ↪ F M
  hrows : ∀ i, rows i ⊆ U ∧ (rows i).card = d ∧ apex ∉ rows i
  A : ↥P → CX M
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  sep : ∀ i (s : F M), s.card = d → ¬ s ⊆ U →
    ∀ t ∈ A i, s ⊆ t → ∀ z ∈ X, s ⊆ z → z ∈ A i
  other : ∀ i (x : Ch M), On (X \ A i) x → Pure (d+1) x → On (U.powersetCard d) (bd x) →
    liftRows rows i.val.val (bd x) ∈
      LinearMap.range (boundaryMinor (ZMod i.val.val) a b).mulVecLin

theorem attached_bound {m d n : ℕ} {P : Finset Nat.Primes} {a b : Fin n ↪ Finset ℕ}
    (h : Attached P m d a b) (hmo : MO) :
    ∑ p ∈ P, (n - (boundaryMinor (ZMod p.val) a b).rank) ≤ (m+1).choose d := by
  obtain ⟨T,ht⟩ := span_induction hmo h.hx h.he h.hu h.hv h.hw h.hne d h.hm
  let q (i : ↥P) := i.val.val
  let B (i : ↥P) := boundaryMinor (ZMod (q i)) a b
  let ν (i : ↥P) := n - (B i).rank
  have dets (i : ↥P) := detectors (q i) (B i)
  choose g hg hg0 using dets
  let φ (i : ↥P) := (g i).comp (liftRows h.rows (q i))
  have hφ (i : ↥P) (j : Fin (ν i)) :
      ∃ z, On (h.U.powersetCard d) z ∧ bd z = 0 ∧
        ∀ k, φ i z k = if j=k then 1 else 0 := by
    obtain ⟨y,hy⟩ := hg i (fun k => if j=k then 1 else 0)
    obtain ⟨z,hz,hz',hv⟩ := boundary_cone_project h.ha d h.rows h.hrows (q i) y
    exact ⟨z,hz,hz',fun k => congrFun ((congrArg (g i) hv).trans hy) k⟩
  have hcut (i : ↥P) (x : Ch h.M) (hx : On h.X x) (hp : Pure (d+1) x)
      (hb : On (h.U.powersetCard d) (bd x)) :
      On (h.U.powersetCard d) (bd (mask (h.A i) x)) ∧
        φ i (bd (mask (h.A i) x)) = φ i (bd x) := by
    have hb' := cut_support (h.sep i) x hx hp hb
    refine ⟨hb',?_⟩
    have hrest : On (h.X \ h.A i) (x-mask (h.A i) x) := by
      intro s hs
      by_cases hm : s ∈ h.A i
      · simp [mask_apply,hm]
      have hn : s ∉ h.X := fun h' => hs (Finset.mem_sdiff.mpr ⟨h',hm⟩)
      simp [mask_apply,hm,hx s hn]
    have ho := h.other i _ hrest (hp.minus (hp.masked _)) (by rw [bd_sub]; exact hb.sub hb')
    have hg' := hg0 i _ ho
    change φ i (bd (x-mask (h.A i) x)) = 0 at hg'
    rw [bd_sub,map_sub,sub_eq_zero] at hg'
    exact hg'.symm
  have ht' := obstruction ht h.hsub (fun _ hs => (Finset.mem_powersetCard.mp hs).2)
    q ν (fun i => i.val.property.one_lt) h.A h.disj φ hφ hcut
  rw [Finset.card_powersetCard,h.hU] at ht'
  rw [← Finset.sum_attach]
  exact ht'

def AttachmentLemma : Prop :=
  ∀ (P : Finset Nat.Primes) (m d n : ℕ) (a b : Fin n ↪ Finset ℕ), 3 ≤ d →
    (∀ i, a i ⊆ Finset.range m ∧ (a i).card = d) →
    (∀ i, b i ⊆ Finset.range m ∧ (b i).card = d+1) →
    (boundaryMinor ℚ a b).rank = n → Nonempty (Attached P m d a b)

theorem conditional_disproof (hatt : AttachmentLemma) : ¬ MO := by
  intro hmo
  obtain ⟨P,m,d,n,a,b,hd,ha,hb,hr,hbad⟩ := large_losses
  obtain ⟨h⟩ := hatt P m d n a b hd ha hb hr
  have he := attached_bound h hmo
  omega
end OMA.Aux_S_mo_364725

/-! ## 4. Horn completion and abelian group relations

A list of length d+1 records the faces of a cell, with 0 for an inactive
face. Compatibility among d+2 lists identifies the two readings of each
edge of a complete graph. A horn rule infers one list from all the others.

First consider relations supported in three consecutive slots. On classes,
a triple (a,b,c) asserts b = a*c. The four-vertex horn gives associativity.
Translations across two overlapping triples identify their products in
opposite order. A five-vertex configuration forces commutativity. Moving
entries along the list now gives the alternating-sum criterion `Closed.full`.
-/
namespace OMA.Aux_S_mo_364725
namespace Horn
variable {E : Type} [Zero E]

/-- A compatible tetrahedron may be completed at any missing facet. -/
structure Law (E : Type) [Zero E] where
  r : E → E → E → Prop
  right (x : E) : r x x 0
  left (x : E) : r 0 x x
  prod (x y : E) : ∃ z, r x z y
  inverse (x : E) : ∃ y, r y 0 x
  h0 {a b c d e f : E} : r a d e → r b d f → r c e f → r a b c
  h1 {a b c d e f : E} : r a b c → r b d f → r c e f → r a d e
  h2 {a b c d e f : E} : r a b c → r a d e → r c e f → r b d f
  h3 {a b c d e f : E} : r a b c → r a d e → r b d f → r c e f

namespace Law
variable (L : Law E) {a b c d e f : E}

theorem rel_symm (h : L.r a b 0) : L.r b a 0 := L.h2 h (L.right _) (L.right _)
theorem rel_trans (h : L.r a b 0) (h' : L.r b c 0) : L.r a c 0 :=
  L.h1 h h' (L.right _)
theorem rel_flip (h : L.r a b 0) : L.r 0 b a := L.h1 (L.left a) h (L.right _)
theorem rel_first (h : L.r a b 0) (h' : L.r a d e) : L.r b d e :=
  L.h2 h h' (L.left _)
theorem rel_second (h : L.r a b c) (h' : L.r b d 0) : L.r a d c :=
  L.h1 h h' (L.right _)
theorem rel_third (h : L.r a b c) (h' : L.r c d 0) : L.r a b d :=
  L.h1 h (L.right _) h'
theorem rel_unique (h : L.r a b c) (h' : L.r a d c) : L.r b d 0 :=
  L.h2 h h' (L.right _)

def st : Setoid E where
  r a b := L.r a b 0
  iseqv := ⟨L.right,fun h => L.rel_symm h,fun h h' => L.rel_trans h h'⟩

def Q := Quotient L.st

def q (x : E) : L.Q := Quotient.mk L.st x

theorem onto : Function.Surjective L.q := by
  intro a
  exact Quotient.exists_rep a

@[simp] theorem q_eq {x y : E} : L.q x = L.q y ↔ L.r x y 0 :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

noncomputable def mulAux (x y : E) := Classical.choose (L.prod x y)
theorem aux (x y : E) : L.r x (L.mulAux x y) y := Classical.choose_spec (L.prod x y)

noncomputable instance instMul : Mul L.Q where
  mul := Quotient.lift₂ (fun x y => L.q (L.mulAux x y)) (by
    intro x y x' y' hx hy
    exact L.q_eq.mpr (L.rel_unique (L.rel_third (L.rel_first hx (L.aux x y)) hy) (L.aux _ _)))

instance : One L.Q where one := L.q 0

theorem q_zero : L.q 0 = 1 := rfl
theorem q_mul (a b : E) : L.q a * L.q b = L.q (L.mulAux a b) := rfl

theorem relation (a b c : E) : L.r a b c ↔ L.q b = L.q a * L.q c := by
  rw [L.q_mul,L.q_eq]
  exact ⟨fun h => L.rel_unique h (L.aux _ _),fun h =>
    L.rel_second (L.aux _ _) (L.rel_symm h)⟩

theorem assocQ (x y z : L.Q) : x*y*z = x*(y*z) := by
  obtain ⟨a,rfl⟩ := L.onto x
  obtain ⟨b,rfl⟩ := L.onto y
  obtain ⟨c,rfl⟩ := L.onto z
  rw [L.q_mul,L.q_mul,L.q_mul b c]
  exact (L.relation ..).mp (L.h1 (L.aux a b) (L.aux _ c) (L.aux b c))

noncomputable instance monoidQ : Monoid L.Q where
  mul_assoc := L.assocQ
  one_mul x := by
    obtain ⟨a,rfl⟩ := L.onto x
    exact ((L.relation ..).mp (L.left a)).symm
  mul_one x := by
    obtain ⟨a,rfl⟩ := L.onto x
    exact ((L.relation ..).mp (L.right a)).symm

theorem invQ (x : L.Q) : ∃ y : L.Q, y*x=1 := by
  obtain ⟨a,rfl⟩ := L.onto x
  obtain ⟨b,hb⟩ := L.inverse a
  exact ⟨L.q b,((L.relation ..).mp hb).symm⟩

noncomputable instance groupQ : Group L.Q where
  inv x := Classical.choose (L.invQ x)
  inv_mul_cancel x := Classical.choose_spec (L.invQ x)
end Law

def four (i : ℕ) (a b c e : E) (j : ℕ) : E :=
  if j=i then a else if j=i+1 then b else if j=i+2 then c else if j=i+3 then e else 0

def three (i : ℕ) (a b c : E) := four i a b c 0

structure Adjacent (L M : Law E) (R : E → E → E → E → Prop) : Prop where
  old (a b c : E) : R a b c 0 ↔ L.r a b c
  new (a b c : E) : R 0 a b c ↔ M.r a b c
  rightPair {a b c d b' c' z : E} : L.r b b' z → L.r c c' z → (R a b c d ↔ R a b' c' d)
  leftPair {a b c d b' c' z : E} : M.r z b b' → M.r z c c' → (R a b c d ↔ R a b' c' d)
  lastPair {a b c d c' d' z : E} : M.r c c' z → M.r d d' z → (R a b c d ↔ R a b c' d')
  five {a b c d e f : E} : R a 0 b c → R a 0 d e → R b d 0 f → R c e 0 f

namespace Adjacent
variable {L M : Law E} {R : E → E → E → E → Prop} (H : Adjacent L M R)
include H

theorem rev_imp {a b c : E} (h : M.r a b c) : L.r c b a :=
  (H.old ..).mp ((H.leftPair h (M.right a)).mpr ((H.old ..).mpr (L.right _)))

theorem rev (a b c : E) : M.r a b c ↔ L.r c b a := by
  refine ⟨H.rev_imp,fun h => ?_⟩
  obtain ⟨x,hx⟩ := M.prod a c
  have he := L.rel_unique (H.rev_imp hx) h
  have hm := (H.new ..).mp ((H.rightPair he (L.right x)).mp ((H.new ..).mpr (M.right _)))
  exact M.rel_second hx (M.rel_symm hm)

theorem four_eq (a b c d : E) : R a b c d ↔ L.q b = L.q a * (L.q d)⁻¹ * L.q c := by
  obtain ⟨w,hw⟩ := L.onto (L.q d)⁻¹
  obtain ⟨u,hu⟩ := L.prod w c
  have h₁ := (H.rev _ _ _).mpr hu
  have h₂ : M.r d 0 w := by
    rw [H.rev,L.relation,L.q_zero,hw,inv_mul_cancel]
  rw [H.lastPair h₁ h₂,H.old,L.relation,(L.relation ..).mp hu,hw,mul_assoc]

theorem commute (x y : L.Q) : x*y = y*x := by
  obtain ⟨a,ha⟩ := L.onto x
  obtain ⟨f,hf⟩ := L.onto y⁻¹
  obtain ⟨d,hd⟩ := L.onto y
  obtain ⟨e,he⟩ := L.onto (y*x)
  have h₁ : R a 0 0 a := by simp [H.four_eq,L.q_zero]
  have h₂ : R a 0 d e := by simp [H.four_eq,L.q_zero,ha,he,hd]
  have h₃ : R 0 d 0 f := by simp [H.four_eq,L.q_zero,hf,hd]
  have h₄ := (H.four_eq ..).mp (H.five h₁ h₂ h₃)
  simpa [he,ha,hf,L.q_zero] using h₄.symm
end Adjacent
end Horn
end OMA.Aux_S_mo_364725

namespace OMA.Aux_S_mo_364725.Horn
variable {E : Type} [Zero E] {d : ℕ}

def dbl (i : ℕ) (x : E) (j : ℕ) := if j=i ∨ j=i+1 then x else 0

def Fits (d : ℕ) (f : ℕ → ℕ → E) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ d+1 → f i (j-1) = f j i

structure Closed (d : ℕ) (R : (ℕ → E) → Prop) : Prop where
  eq {f g : ℕ → E} : (∀ j, j ≤ d → f j = g j) → R f → R g
  zero : R 0
  double (i : ℕ) : i < d → ∀ x : E, R (dbl i x)
  prod (i : ℕ) : i+2 ≤ d → ∀ a c : E, ∃ b, R (three i a b c)
  inv (i : ℕ) : i+2 ≤ d → ∀ c : E, ∃ a, R (three i a 0 c)
  horn (f : ℕ → ℕ → E) (u : ℕ) : u ≤ d+1 → Fits d f →
    (∀ j, j ≤ d+1 → j ≠ u → R (f j)) → R (f u)

def quad (i : ℕ) (a b c d e f : E) (k : ℕ) :=
  if k=i then three i a b c else if k=i+1 then three i a d e
  else if k=i+2 then three i b d f else if k=i+3 then three i c e f else 0

def quint (i : ℕ) (a b c d e f : E) (k : ℕ) :=
  if k=i then four i a 0 b c else if k=i+1 then four i a 0 d e
  else if k=i+3 then four i b d 0 f else if k=i+4 then four i c e 0 f else 0

set_option maxHeartbeats 800000 in
theorem quad_fits (i : ℕ) (a b c g e f : E) : Fits d (quad i a b c g e f) := by
  intro j k hjk hk
  unfold quad
  split_ifs <;> first | omega | (simp only [three,four,Pi.zero_apply] <;> split_ifs <;> first | rfl | omega)

set_option maxHeartbeats 800000 in
theorem quint_fits (i : ℕ) (a b c g e f : E) : Fits d (quint i a b c g e f) := by
  intro j k hjk hk
  unfold quint
  split_ifs <;> first | omega | (simp only [four,Pi.zero_apply] <;> split_ifs <;> first | rfl | omega)

namespace Closed
variable {R : (ℕ → E) → Prop} (H : Closed d R)
include H

def law (i : ℕ) (hi : i+2 ≤ d) : Law E where
  r a b c := R (three i a b c)
  right x := H.eq (f := dbl i x) (by
    intro j hj
    simp only [three,four,dbl]
    split_ifs <;> first | rfl | omega) (H.double _ (by omega) _)
  left x := H.eq (f := dbl (i+1) x) (by
    intro j hj
    simp only [three,four,dbl]
    split_ifs <;> first | rfl | omega) (H.double _ (by omega) _)
  prod := H.prod _ hi
  inverse := H.inv _ hi
  h0 {a b c l e f} h1 h2 h3 := by
    have hh := H.horn (quad i a b c l e f) (i+0) (by omega) (quad_fits _ _ _ _ _ _ _) (by
      intro j hj hn
      unfold quad
      split_ifs <;> first | assumption | exact H.zero | omega)
    simpa [quad] using hh
  h1 {a b c l e f} h0 h2 h3 := by
    have hh := H.horn (quad i a b c l e f) (i+1) (by omega) (quad_fits _ _ _ _ _ _ _) (by
      intro j hj hn
      unfold quad
      split_ifs <;> first | assumption | exact H.zero)
    simpa [quad] using hh
  h2 {a b c l e f} h0 h1 h3 := by
    have hh := H.horn (quad i a b c l e f) (i+2) (by omega) (quad_fits _ _ _ _ _ _ _) (by
      intro j hj hn
      unfold quad
      split_ifs <;> first | assumption | exact H.zero)
    simpa [quad] using hh
  h3 {a b c l e f} h0 h1 h2 := by
    have hh := H.horn (quad i a b c l e f) (i+3) (by omega) (quad_fits _ _ _ _ _ _ _) (by
      intro j hj hn
      unfold quad
      split_ifs <;> first | assumption | exact H.zero)
    simpa [quad] using hh
theorem fifth (i : ℕ) (hi : i+3 ≤ d) {a b c g e f : E}
    (ha : R (four i a 0 b c)) (hb : R (four i a 0 g e)) (hc : R (four i b g 0 f)) :
    R (four i c e 0 f) := by
  have hh := H.horn (quint i a b c g e f) (i+4) (by omega) (quint_fits _ _ _ _ _ _ _) (by
    intro j hj hn
    unfold quint
    split_ifs <;> first | assumption | exact H.zero)
  simpa [quint] using hh
end Closed

end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {E : Type} [Zero E] {d : ℕ}

def rt (i : ℕ) (x y : ℕ → E) (z : E) (k : ℕ) :=
  if k=i+0 then x else
  if k=i+1 then y else
  if k=i+2 then three i (x (i+1)) (y (i+1)) z else
  if k=i+3 then three i (x (i+2)) (y (i+2)) z else
  if k < i then dbl (i-1) (x k) else dbl (i) (x (k-1))

set_option maxHeartbeats 1800000 in
theorem rt_fits (i : ℕ) (x y : ℕ → E) (z : E)
    (hs : ∀ j, j ≤ d → j ≠ i+1 → j ≠ i+2 → x j = y j) : Fits d (rt i x y z) := by
  intro j k hjk hk
  unfold rt
  split_ifs <;> first | omega | (
    try simp only [three,four,dbl] <;> split_ifs <;>
      first | rfl | omega | (apply hs <;> omega) | (symm; apply hs <;> omega) | (congr 1; omega))
  all_goals rw [← hs j (by omega) (by omega) (by omega)]; congr 1; omega

theorem Closed.rtMove {R : (ℕ → E) → Prop} (H : Closed d R) (i : ℕ) (hi : i+2 ≤ d)
    (x y : ℕ → E) (z : E) (hs : ∀ j, j ≤ d → j ≠ i+1 → j ≠ i+2 → x j = y j)
    (ha : R (three i (x (i+1)) (y (i+1)) z)) (hb : R (three i (x (i+2)) (y (i+2)) z)) : R x ↔ R y := by
  constructor
  · intro h
    have hh := H.horn (rt i x y z) (i+1) (by omega) (rt_fits i x y z hs) (by
      intro j hj hn
      unfold rt
      split_ifs <;> first | assumption | omega | exact H.double _ (by omega) _)
    simpa [rt] using hh
  · intro h
    have hh := H.horn (rt i x y z) (i+0) (by omega) (rt_fits i x y z hs) (by
      intro j hj hn
      unfold rt
      split_ifs <;> first | assumption | omega | exact H.double _ (by omega) _)
    simpa [rt] using hh
def lt (i : ℕ) (x y : ℕ → E) (z : E) (k : ℕ) :=
  if k=i+0 then three i z (x i) (y i) else
  if k=i+1 then three i z (x (i+1)) (y (i+1)) else
  if k=i+2 then x else
  if k=i+3 then y else
  if k < i then dbl (i+2-1) (x k) else dbl (i+2) (x (k-1))

set_option maxHeartbeats 1800000 in
theorem lt_fits (i : ℕ) (x y : ℕ → E) (z : E)
    (hs : ∀ j, j ≤ d → j ≠ i → j ≠ i+1 → x j = y j) : Fits d (lt i x y z) := by
  intro j k hjk hk
  unfold lt
  split_ifs <;> first | omega | (
    try simp only [three,four,dbl] <;> split_ifs <;>
      first | rfl | omega | (apply hs <;> omega) | (symm; apply hs <;> omega) | (congr 1; omega))
  all_goals rw [← hs j (by omega) (by omega) (by omega)]; congr 1; omega

theorem Closed.ltMove {R : (ℕ → E) → Prop} (H : Closed d R) (i : ℕ) (hi : i+2 ≤ d)
    (x y : ℕ → E) (z : E) (hs : ∀ j, j ≤ d → j ≠ i → j ≠ i+1 → x j = y j)
    (ha : R (three i z (x i) (y i))) (hb : R (three i z (x (i+1)) (y (i+1)))) : R x ↔ R y := by
  constructor
  · intro h
    have hh := H.horn (lt i x y z) (i+3) (by omega) (lt_fits i x y z hs) (by
      intro j hj hn
      unfold lt
      split_ifs <;> first | assumption | omega | exact H.double _ (by omega) _)
    simpa [lt] using hh
  · intro h
    have hh := H.horn (lt i x y z) (i+2) (by omega) (lt_fits i x y z hs) (by
      intro j hj hn
      unfold lt
      split_ifs <;> first | assumption | omega | exact H.double _ (by omega) _)
    simpa [lt] using hh
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {E : Type} [Zero E] {d : ℕ} {R : (ℕ → E) → Prop}
namespace Closed
variable (H : Closed d R)
include H
theorem adj (i : ℕ) (hi : i+3 ≤ d) :
    Adjacent (H.law i (by omega)) (H.law (i+1) (by omega)) (fun a b c e => R (four i a b c e)) where
  old _ _ _ := Iff.rfl
  new a b c := by
    change R (four i 0 a b c) ↔ R (three (i+1) a b c)
    have he : four i 0 a b c = three (i+1) a b c := by
      funext j
      simp only [three,four]
      split_ifs <;> first | rfl | omega
    rw [he]
  rightPair {a b c e b' c' z} hb hc := by
    apply H.rtMove i (by omega) _ _ z
    · intro j hj hj' hj''
      simp [four,hj',hj'']
    · simpa [four] using (show R (three i b b' z) from hb)
    · simpa [four] using (show R (three i c c' z) from hc)
  leftPair {a b c e b' c' z} hb hc := by
    apply H.ltMove (i+1) (by omega) _ _ z
    · intro j hj hj' hj''
      simp [four,hj',hj'']
    · simpa [four] using (show R (three (i+1) z b b') from hb)
    · simpa [four,show i+1+1 ≠ i by omega] using (show R (three (i+1) z c c') from hc)
  lastPair {a b c e c' e' z} hc he := by
    apply H.rtMove (i+1) (by omega) _ _ z
    · intro j hj hj' hj''
      simp [four,hj',hj'']
    · simpa [four,show i+1+1 ≠ i by omega] using (show R (three (i+1) c c' z) from hc)
    · simpa [four,show i+1+2 ≠ i by omega] using (show R (three (i+1) e e' z) from he)
  five := H.fifth i hi
end Closed
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {E : Type} [Zero E] {d : ℕ} {R : (ℕ → E) → Prop}

namespace Closed
variable (H : Closed d R)
include H

theorem triples (hd : 3 ≤ d) :
    ∃ (G : Type) (_ : AddCommGroup G) (q : E → G), q 0 = 0 ∧ Function.Surjective q ∧
      ∀ i, i+2 ≤ d → ∀ a b c, R (three i a b c) ↔ q b = q a + q c := by
  let L := H.law 0 (by omega)
  have hm : ∀ x y : L.Q, x * y = y * x := (H.adj 0 (by omega)).commute
  let : CommGroup L.Q := { L.groupQ with mul_comm := hm }
  refine ⟨Additive L.Q, inferInstance, fun a => Additive.ofMul (L.q a), rfl, ?_, ?_⟩
  · intro x
    obtain ⟨a,ha⟩ := L.onto x.toMul
    exact ⟨a,congrArg Additive.ofMul ha⟩
  · intro i hi a b c
    change R (three i a b c) ↔ L.q b = L.q a * L.q c
    induction i generalizing a b c with
    | zero => exact L.relation _ _ _
    | succ i ih =>
      have ht : R (three (i+1) a b c) ↔ R (three i c b a) := (H.adj i (by omega)).rev _ _ _
      rw [ht,ih (by omega),hm]

theorem cong {f g : ℕ → E} (h : ∀ j, j ≤ d → f j = g j) : R f ↔ R g :=
  ⟨H.eq h,H.eq (fun j hj => (h j hj).symm)⟩

theorem step {G : Type} [AddCommGroup G] (q : E → G)
    (hz : q 0 = 0) (hs : Function.Surjective q)
    (ht : ∀ i, i+2 ≤ d → ∀ a b c, R (three i a b c) ↔ q b = q a + q c)
    (hd : 3 ≤ d) (n : ℕ) (hn : n ≤ d) (x : ℕ → E) (hx : ∀ j, n < j → j ≤ d → x j = 0) :
    R x ↔ ∑ j ∈ Finset.range (n+1), ((-1:ℤ)^j) • q (x j) = 0 := by
  induction n generalizing x with
  | zero =>
    have he : R x ↔ R (three 0 (x 0) 0 0) := H.cong (by
      intro j hj
      by_cases hj' : j = 0
      · simp [hj',three,four]
      simp [hx j (by omega) hj,three,four,hj'])
    rw [he,ht 0 (by omega)]
    simp [hz,eq_comm]
  | succ n ih =>
    cases n with
    | zero =>
      have he : R x ↔ R (three 0 (x 0) (x 1) 0) := H.cong (by
        intro j hj
        by_cases hj' : j = 0
        · simp [hj',three,four]
        by_cases hj'' : j = 1
        · simp [hj'',three,four]
        simp [hx j (by omega) hj,three,four,hj',hj''])
      rw [he,ht 0 (by omega)]
      simp [Finset.sum_range_succ,hz,← sub_eq_add_neg,eq_comm]
      exact ⟨fun h => (sub_eq_zero.mpr h).symm, fun h => sub_eq_zero.mp h.symm⟩
    | succ i =>
      obtain ⟨z,hz'⟩ := hs (-q (x (i+2)))
      obtain ⟨a,ha⟩ := hs (q (x (i+1)) + q z)
      let y := fun j => if j = i+1 then a else if j = i+2 then 0 else x j
      have he : R x ↔ R y := by
        apply H.rtMove i (by omega) _ _ z
        · intro j hj h1 h2
          simp [y,h1,h2]
        · rw [ht i (by omega)]
          simp [y,ha]
        · rw [ht i (by omega)]
          simp [y,hz,hz']
      have hy : ∀ j, i+1 < j → j ≤ d → y j = 0 := by
        intro j h1 h2
        unfold y
        split_ifs <;> first | rfl | omega | apply hx <;> omega
      rw [he,ih (by omega) y hy]
      have hs' : ∑ j ∈ Finset.range (i+1), ((-1:ℤ)^j) • q (y j) =
          ∑ j ∈ Finset.range (i+1), ((-1:ℤ)^j) • q (x j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        simp [y,show j ≠ i+1 by omega,show j ≠ i+2 by omega]
      rw [Finset.sum_range_succ _ (i+2),Finset.sum_range_succ _ (i+1),
          Finset.sum_range_succ _ (i+1),hs']
      simp [y,ha,hz',smul_add,pow_succ,add_assoc]

theorem full (hd : 3 ≤ d) :
    ∃ (G : Type) (_ : AddCommGroup G) (q : E → G), q 0 = 0 ∧ Function.Surjective q ∧
      (∀ i, i+2 ≤ d → ∀ a b c, R (three i a b c) ↔ q b = q a + q c) ∧
      ∀ x, R x ↔ ∑ j ∈ Finset.range (d+1), ((-1:ℤ)^j) • q (x j) = 0 := by
  obtain ⟨G,hG,q,hz,hs,ht⟩ := H.triples hd
  exact ⟨G,hG,q,hz,hs,ht,fun x => H.step q hz hs ht hd d le_rfl x (by intros; omega)⟩
end Closed
end OMA.Aux_S_mo_364725.Horn

/-! ## 5. Finite witnesses for the horn rules

Terms name cells of size d. Each formal sum or inverse comes with a defining
cell of size d+1. Further cells of size d+1 record the inferences. The
associated cells of size d+2 have unit coefficient on the inferred cell.
An adjacent double uses a triangle with the same label on each of its edges.

`known_unit` derives a singleton list whenever all abelian assignments
satisfying the old equations kill its entry. `Fr.Ready` retains a finite set
of witnesses closed under all dependencies. The subsequent extension
lemmas eliminate the extra coordinates in the cochain equations.
-/
namespace OMA.Aux_S_mo_364725.Horn
variable {d n : ℕ}

abbrev Base (n : ℕ) := Fin n → ℕ → Option (Fin n)

inductive Term (d n : ℕ) where
  | nil
  | old (i : Fin n)
  | add (i : Fin (d-1)) (x y : Term d n)
  | neg (i : Fin (d-1)) (x : Term d n)

namespace Term
instance : Zero (Term d n) := ⟨nil⟩
def gen : Option (Fin n) → Term d n
  | none => 0
  | some i => old i

def privateE : Term d n → Prop
  | add .. | neg .. => True
  | _ => False

def defining : Term d n → ℕ → Term d n
  | add i x y => three i x (add i x y) y
  | neg i x => three i (neg i x) 0 x
  | _ => 0

def ev {A : Type} [AddCommGroup A] (v : Fin n → A) : Term d n → A
  | nil => 0
  | old i => v i
  | add _ x y => ev v x + ev v y
  | neg _ x => -ev v x

@[simp] theorem ev_zero {A : Type} [AddCommGroup A] (v : Fin n → A) :
    ev (d:=d) v 0 = 0 := rfl

end Term

inductive Fr (d n : ℕ) where
  | nil
  | old (i : Fin n)
  | prim (x : Term d n)
  | double (i : Fin d) (x : Term d n)
  | horn (u : Fin (d+2)) (x : ℕ → Term d n) (ch : ℕ → Fr d n)

namespace Fr
instance : Zero (Fr d n) := ⟨nil⟩

def row (B : Base n) : Fr d n → ℕ → Term d n
  | nil => 0
  | old i => fun j => Term.gen (B i j)
  | prim x => x.defining
  | double i x => dbl i x
  | horn _ x _ => x

def top : Fr d n → Prop
  | double .. | horn .. => True
  | _ => False

def faces : Fr d n → ℕ → Fr d n
  | double i x => fun j => if i.val ≤ j ∧ j ≤ i.val+2 then double i x else 0
  | horn u x ch => fun j => if j=u.val then horn u x ch else ch j
  | _ => 0

inductive Valid (B : Base n) : Fr d n → Prop where
  | nil : Valid B 0
  | old (i : Fin n) : Valid B (.old i)
  | prim (x : Term d n) : x.privateE → Valid B (.prim x)
  | double (i : Fin d) (x : Term d n) : Valid B (.double i x)
  | horn (u : Fin (d+2)) (x : ℕ → Term d n) (ch : ℕ → Fr d n) :
      (∀ j, j ≤ d+1 → j ≠ u.val → Valid B (ch j)) →
      Fits d (fun j => row B (faces (.horn u x ch) j)) → Valid B (.horn u x ch)

variable {B : Base n}

theorem compatible (f : Fr d n) (hf : Valid B f) :
    Fits d (fun j => row B (faces f j)) := by
  cases hf with
  | horn _ _ _ _ h => exact h
  | double i x =>
    intro j k hjk hk
    simp only [faces]
    split_ifs <;> simp only [row,dbl,Pi.zero_apply] <;>
      split_ifs <;> first | rfl | omega
  | _ => exact fun _ _ _ _ => rfl

def Known (d : ℕ) (B : Base n) (x : ℕ → Term d n) : Prop :=
  ∃ f : Fr d n, Valid B f ∧ ∀ j, j ≤ d → row B f j = x j

theorem saturated (B : Base n) (d : ℕ) : Closed d (Known d B) where
  eq h hx := by
    obtain ⟨f,hf,hx⟩ := hx
    exact ⟨f,hf,fun j hj => (hx j hj).trans (h j hj)⟩
  zero := ⟨0,.nil,fun _ _ => rfl⟩
  double i hi x := ⟨.double ⟨i,hi⟩ x,.double _ _,fun _ _ => rfl⟩
  prod i hi a c := by
    let t : Term d n := .add ⟨i,by omega⟩ a c
    exact ⟨t,.prim t,.prim _ trivial,fun _ _ => rfl⟩
  inv i hi c := by
    let t : Term d n := .neg ⟨i,by omega⟩ c
    exact ⟨t,.prim t,.prim _ trivial,fun _ _ => rfl⟩
  horn f u hu hf h := by
    classical
    have hh : ∀ j : ℕ, ∃ t : Fr d n, Valid B t ∧
        (j ≤ d+1 → j ≠ u → ∀ k, k ≤ d → row B t k = f j k) := by
      intro j
      by_cases hj : j ≤ d+1 ∧ j ≠ u
      · obtain ⟨t,ht,ht'⟩ := h j hj.1 hj.2
        exact ⟨t,ht,fun _ _ => ht'⟩
      exact ⟨0,.nil,fun h1 h2 => (hj ⟨h1,h2⟩).elim⟩
    choose ch hv hw using hh
    let t : Fr d n := .horn ⟨u,by omega⟩ (f u) ch
    refine ⟨t,.horn _ _ _ (fun j _ _ => hv j) ?_,fun _ _ => rfl⟩
    have he (j : ℕ) (hj : j ≤ d+1) (k : ℕ) (hk : k ≤ d) :
        row B (faces t j) k = f j k := by
      simp only [t,faces]
      split
      · next hju => subst j; rfl
      · next hju => exact hw j hj hju _ hk
    intro i j hij hj
    exact (he i (by omega) _ (by omega)).trans ((hf i j hij hj).trans (he j hj _ (by omega)).symm)

end Fr

def alt {A : Type} [AddCommGroup A] {E : Type} (k : ℕ) (q : E → A) (x : ℕ → E) : A :=
  ∑ j ∈ Finset.range k, ((-1:ℤ)^j) • q (x j)

def lift0 {A : Type} [Zero A] (v : Fin n → A) : Option (Fin n) → A
  | none => 0
  | some i => v i

theorem known_unit (hd : 3 ≤ d) (B : Base n) (x : Term d n)
    (hx : ∀ (A : Type) [AddCommGroup A] (v : Fin n → A),
      (∀ j, alt (d+1) (lift0 v) (B j) = 0) → Term.ev v x = 0) :
    Fr.Known d B (three 0 x 0 0) := by
  obtain ⟨G,hG,q,hz,hs,ht,hr⟩ := (Fr.saturated B d).full hd
  let v : Fin n → G := fun i => q (.old i)
  have hv (j : Fin n) : alt (d+1) (lift0 v) (B j) = 0 := by
    have h := (hr _).mp (show Fr.Known d B (Fr.row B (.old j)) from
      ⟨.old j,.old j,fun _ _ => rfl⟩)
    have he (k : ℕ) : q (Fr.row B (.old j) k) = lift0 v (B j k) := by
      simp only [Fr.row]
      cases (B j k) <;> simp [Term.gen,lift0,hz,v]
    simpa only [he,alt] using h
  have he (t : Term d n) : q t = Term.ev v t := by
    induction t with
    | nil => exact hz
    | old => rfl
    | add i a c ha hc =>
      rw [Term.ev,← ha,← hc]
      exact (ht i (by omega) _ _ _).mp ⟨.prim (.add i a c),.prim _ trivial,fun _ _ => rfl⟩
    | neg i a ha =>
      rw [Term.ev,← ha]
      have h := (ht i (by omega) (.neg i a) 0 a).mp
        ⟨.prim (.neg i a),.prim _ trivial,fun _ _ => rfl⟩
      exact eq_neg_of_add_eq_zero_left (h.symm.trans hz)
  rw [ht 0 (by omega),hz,he x,hx G v hv,zero_add]
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {d n : ℕ} {B : Base n}
namespace Fr
open Classical
def Has (S : Finset (Fr d n)) (x : Term d n) := x.privateE → prim x ∈ S

structure Ready (B : Base n) (S : Finset (Fr d n)) : Prop where
  nil : (0 : Fr d n) ∈ S
  old (i : Fin n) : Fr.old i ∈ S
  good (f : Fr d n) : f ∈ S → Valid B f
  low (f : Fr d n) : f ∈ S → ∀ j, j ≤ d → Has S (row B f j)
  high (f : Fr d n) : f ∈ S → ∀ j, j ≤ d+1 → faces f j ∈ S

theorem Has.mono {S T : Finset (Fr d n)} (h : S ⊆ T) {x : Term d n}
    (h' : Has S x) : Has T x := fun hx => h (h' hx)

theorem base_ready (B : Base n) : ∃ S : Finset (Fr d n), Ready B S := by
  refine ⟨insert 0 (Finset.univ.image old),Finset.mem_insert_self ..,
    fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),?_,?_,?_⟩
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_image] at hf
    rcases hf with rfl|⟨i,_,rfl⟩
    · exact .nil
    · exact .old _
  · intro f hf j hj hx
    simp only [Finset.mem_insert,Finset.mem_image] at hf
    rcases hf with rfl|⟨i,_,rfl⟩
    · exact False.elim hx
    · simp only [row] at hx
      cases h : B i j <;> rw [h] at hx <;> exact False.elim hx
  · intro f hf j _
    simp only [Finset.mem_insert,Finset.mem_image] at hf
    rcases hf with rfl|⟨i,_,rfl⟩ <;> exact Finset.mem_insert_self ..

theorem Ready.ins {S : Finset (Fr d n)} (h : Ready B S)
    (f : Fr d n) (hf : Valid B f)
    (hl : ∀ j, j ≤ d → Has (Insert.insert f S) (row B f j))
    (hh : ∀ j, j ≤ d+1 → faces f j ∈ Insert.insert f S) :
    Ready B (Insert.insert f S) := by
  refine ⟨Finset.mem_insert_of_mem h.nil,fun i => Finset.mem_insert_of_mem (h.old i),?_,?_,?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hf
    exact h.good _ hg
  · intro g hg j hj
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hl j hj
    exact Has.mono (Finset.subset_insert _ _) (h.low _ hg j hj)
  · intro g hg j hj
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hh j hj
    exact Finset.mem_insert_of_mem (h.high _ hg j hj)

theorem Ready.term {S : Finset (Fr d n)} (h : Ready B S) (x : Term d n) :
    ∃ T, S ⊆ T ∧ Ready B T ∧ Has T x := by
  induction x generalizing S with
  | nil => exact ⟨S,le_rfl,h,fun hx => False.elim hx⟩
  | old => exact ⟨S,le_rfl,h,fun hx => False.elim hx⟩
  | add i x y hx hy =>
    obtain ⟨T,hs,ht,h1⟩ := hx h
    obtain ⟨U,hs',hu,h2⟩ := hy ht
    let f : Fr d n := prim (.add i x y)
    refine ⟨insert f U,hs.trans (hs'.trans (Finset.subset_insert _ _)),
      hu.ins f (.prim _ trivial) ?_ ?_,fun _ => Finset.mem_insert_self ..⟩
    · intro j _ hp
      simp only [f,row,Term.defining,three,four] at hp ⊢
      split_ifs at hp ⊢ <;> first | exact False.elim hp | exact Finset.mem_insert_self .. |
        exact Finset.mem_insert_of_mem (hs' (h1 hp)) | exact Finset.mem_insert_of_mem (h2 hp)
    · exact fun _ _ => Finset.mem_insert_of_mem hu.nil
  | neg i x hx =>
    obtain ⟨T,hs,ht,h1⟩ := hx h
    let f : Fr d n := prim (.neg i x)
    refine ⟨insert f T,hs.trans (Finset.subset_insert _ _),
      ht.ins f (.prim _ trivial) ?_ ?_,fun _ => Finset.mem_insert_self ..⟩
    · intro j _ hp
      simp only [f,row,Term.defining,three,four] at hp ⊢
      split_ifs at hp ⊢ <;> first | exact False.elim hp | exact Finset.mem_insert_self .. |
        exact Finset.mem_insert_of_mem (h1 hp)
    · exact fun _ _ => Finset.mem_insert_of_mem ht.nil

theorem Ready.batch {S : Finset (Fr d n)} (h : Ready B S)
    (P : ℕ → Finset (Fr d n) → Prop)
    (mono : ∀ j S T, S ⊆ T → P j S → P j T) (k : ℕ)
    (step : ∀ j, j < k → ∀ T, Ready B T → ∃ U, T ⊆ U ∧ Ready B U ∧ P j U) :
    ∃ T, S ⊆ T ∧ Ready B T ∧ ∀ j, j < k → P j T := by
  induction k with
  | zero => exact ⟨S,le_rfl,h,by intros; omega⟩
  | succ k ih =>
    obtain ⟨T,hs,ht,h1⟩ := ih (fun j hj => step j (by omega))
    obtain ⟨U,hs',hu,h2⟩ := step k (by omega) T ht
    refine ⟨U,hs.trans hs',hu,?_⟩
    intro j hj
    by_cases hj' : j = k
    · exact hj'.symm ▸ h2
    exact mono _ _ _ hs' (h1 j (by omega))

theorem Ready.frame {S : Finset (Fr d n)} (h : Ready B S) {f : Fr d n}
    (hf : Valid B f) : ∃ T, S ⊆ T ∧ Ready B T ∧ f ∈ T := by
  induction hf generalizing S with
  | nil => exact ⟨S,le_rfl,h,h.nil⟩
  | old i => exact ⟨S,le_rfl,h,h.old i⟩
  | prim x hx =>
    obtain ⟨T,hs,ht,h1⟩ := h.term x
    exact ⟨T,hs,ht,h1 hx⟩
  | double i x =>
    obtain ⟨T,hs,ht,h1⟩ := h.term x
    refine ⟨insert (double i x) T,hs.trans (Finset.subset_insert _ _),
      ht.ins _ (.double _ _) ?_ ?_,Finset.mem_insert_self ..⟩
    · intro j _ hp
      simp only [row,dbl] at hp ⊢
      split_ifs at hp ⊢
      · exact Finset.mem_insert_of_mem (h1 hp)
      exact False.elim hp
    · intro j _
      simp only [faces]
      split
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem ht.nil
  | horn u x ch hv hf ih =>
    obtain ⟨T,hs,ht,h1⟩ := h.batch (fun j T => Has T (x j))
      (fun _ _ _ h => Has.mono h) (d+1) (fun j _ _ h => h.term _)
    obtain ⟨U,hs',hu,h2⟩ := ht.batch (fun j T => j ≠ u.val → ch j ∈ T)
      (fun _ _ _ h h' hn => h (h' hn)) (d+2) (by
        intro j hj V hV
        by_cases hn : j = u.val
        · exact ⟨V,le_rfl,hV,fun h => (h hn).elim⟩
        obtain ⟨W,hW,hw,h3⟩ := ih j (by omega) hn hV
        exact ⟨W,hW,hw,fun _ => h3⟩)
    refine ⟨insert (horn u x ch) U,hs.trans (hs'.trans (Finset.subset_insert _ _)),
      hu.ins _ (.horn u x ch hv hf) ?_ ?_,Finset.mem_insert_self ..⟩
    · intro j hj
      exact Has.mono (hs'.trans (Finset.subset_insert _ _)) (h1 j (by omega))
    · intro j hj
      simp only [faces]
      split
      · exact Finset.mem_insert_self ..
      · next hn => exact Finset.mem_insert_of_mem (h2 j (by omega) hn)

end Fr
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {E A : Type} [AddCommGroup A] {d n : ℕ}

theorem alt_congr {k : ℕ} {f g : ℕ → A} (h : ∀ j, j < k → f j = g j) :
    alt k id f = alt k id g := by
  unfold alt
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem twice (k : ℕ) (x : ℕ → ℕ → A)
    (h : ∀ i j, i < j → j ≤ k → x i (j-1) = x j i) :
    alt (k+1) (fun i => alt k id (x i)) id = 0 := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    specialize ih (fun i j h1 h2 => h i j h1 (by omega))
    simp only [alt,id_eq] at ih ⊢
    rw [Finset.sum_range_succ _ (k+1)]
    have hr (i : ℕ) : ∑ j ∈ Finset.range (k+1), ((-1:ℤ)^j) • x i j =
        (∑ j ∈ Finset.range k, ((-1:ℤ)^j) • x i j) + ((-1:ℤ)^k) • x i k :=
      Finset.sum_range_succ _ _
    simp_rw [hr,smul_add]
    rw [Finset.sum_add_distrib,ih,zero_add]
    rw [← smul_add,← hr (k+1)]
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have h' := h i (k+1) (Finset.mem_range.mp hi) le_rfl
    simp only [Nat.add_sub_cancel] at h'
    rw [h',smul_comm ((-1:ℤ)^i),pow_succ (-1:ℤ) k]
    simp

theorem twice_zero (f : ℕ → ℕ → E) (h : Fits d f) (q : E → A) :
    alt (d+2) (alt (d+1) q) f = 0 :=
  twice (d+1) (fun i j => q (f i j)) (fun i j h1 h2 => congrArg q (h i j h1 h2))

theorem sign_cancel (i : ℕ) (a : A) : ((-1:ℤ)^i) • ((-1:ℤ)^i) • a = a := by
  rw [← mul_smul,← mul_pow]
  simp

theorem alt_slot {k u : ℕ} (hu : u < k) (f : ℕ → A) (a : A) :
    alt k id (fun j => if j = u then a else f j) =
    ((-1:ℤ)^u) • a + alt k id (fun j => if j = u then 0 else f j) := by
  have he (j : ℕ) :
      ((-1:ℤ)^j) • (if j = u then a else f j) =
      (if j = u then ((-1:ℤ)^j) • a else 0) +
        ((-1:ℤ)^j) • (if j = u then 0 else f j) := by
    split <;> simp
  simp only [alt,id_eq,he,Finset.sum_add_distrib]
  simp [hu]

theorem alt_short [Zero E] (q : E → A) (hz : q 0 = 0) (i : ℕ) (hi : i+2 ≤ d)
    (a b c : E) : alt (d+1) q (three i a b c) = ((-1:ℤ)^i) • (q a - q b + q c) := by
  have he (j : ℕ) : ((-1:ℤ)^j) • q (three i a b c j) =
      (if j=i then ((-1:ℤ)^i) • q a else 0) +
      (if j=i+1 then ((-1:ℤ)^(i+1)) • q b else 0) +
      (if j=i+2 then ((-1:ℤ)^(i+2)) • q c else 0) := by
    by_cases h0 : j = i
    · simp [h0,three,four]
    by_cases h1 : j = i+1
    · simp [h1,three,four]
    by_cases h2 : j = i+2
    · simp [h2,three,four]
    simp [three,four,h0,h1,h2,hz]
  simp only [alt,he,Finset.sum_add_distrib]
  simp [show i < d+1 by omega,show i+1 < d+1 by omega,show i+2 < d+1 by omega,
    pow_succ,smul_add,sub_eq_add_neg]

theorem alt_triangle [Zero E] (q : E → A) (hz : q 0 = 0) (i : ℕ) (hi : i < d)
    (x : E) : alt (d+2) q (fun j => if i ≤ j ∧ j ≤ i+2 then x else 0) =
      ((-1:ℤ)^i) • q x := by
  have he : (fun j => if i ≤ j ∧ j ≤ i+2 then x else 0) = three i x x x := by
    funext j
    simp only [three,four]
    split_ifs <;> first | rfl | omega
  rw [he,alt_short q hz i (by omega)]
  simp

end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {A : Type} [AddCommGroup A] {d n : ℕ} {B : Base n}

theorem alt_sub {E : Type} (k : ℕ) (q r : E → A) (f : ℕ → E) :
    alt k (fun e => q e - r e) f = alt k q f - alt k r f := by
  simp [alt,smul_sub,Finset.sum_sub_distrib]

theorem alt_map {G : Type} [AddCommGroup G] {E : Type} (k : ℕ) (q : E → G)
    (r : G →+ A) (f : ℕ → E) : alt k (fun e => r (q e)) f = r (alt k q f) := by
  simp [alt,map_sum,map_zsmul]

theorem alt_unit [Zero E] (q : E → A) (hz : q 0 = 0) (hd : 2 ≤ d)
    (x : E) : alt (d+1) q (three 0 x 0 0) = q x := by
  rw [alt_short q hz 0 (by omega)]
  simp [hz]

def Term.solve (v : Fin n → A) (y : Fr d n → A) : Term d n → A
  | .nil => 0
  | .old i => v i
  | .add i a c => solve v y a + solve v y c - ((-1:ℤ)^i.val) • y (.prim (.add i a c))
  | .neg i a => ((-1:ℤ)^i.val) • y (.prim (.neg i a)) - solve v y a

theorem Term.solve_defining (v : Fin n → A) (y : Fr d n → A) (x : Term d n)
    (hx : x.privateE) : alt (d+1) (solve v y) x.defining = y (.prim x) := by
  have hz : solve v y 0 = 0 := rfl
  cases x with
  | nil | old => exact False.elim hx
  | add i a c =>
    rw [defining,alt_short _ hz _ (by omega),solve]
    convert sign_cancel i.val (y (.prim (.add i a c))) using 2
    abel
  | neg i a =>
    rw [defining,alt_short _ hz _ (by omega),hz,solve]
    simp [sign_cancel]

namespace Fr

def solveTop (z : Fr d n → A) : Fr d n → A
  | .double i x => ((-1:ℤ)^i.val) • z (.double i x)
  | .horn u x ch => ((-1:ℤ)^u.val) • (z (.horn u x ch) -
      alt (d+2) id (fun j => if j=u.val then 0 else solveTop z (ch j)))
  | _ => 0

theorem solve_top (z : Fr d n → A) (f : Fr d n) (hf : f.top) :
    alt (d+2) (solveTop z) f.faces = z f := by
  cases f with
  | nil | old | prim => exact False.elim hf
  | double i x =>
    rw [faces,alt_triangle _ (by rfl) _ i.isLt,solveTop,sign_cancel]
  | horn u x ch =>
    have he : alt (d+2) (solveTop z) (faces (horn u x ch)) =
        alt (d+2) id (fun j => if j=u.val then solveTop z (horn u x ch) else solveTop z (ch j)) := by
      unfold alt
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [faces,id_eq]
      split <;> rfl
    rw [he,alt_slot u.isLt,solveTop,sign_cancel,sub_add_cancel]

variable {S : Finset (Fr d n)} (h : Ready B S)
include h

theorem Ready.vanish (y : Fr d n → A) (hy : y 0 = 0) (ho : ∀ i, y (.old i) = 0)
    (hp : ∀ x, x.privateE → prim x ∈ S → y (prim x) = 0)
    (hc : ∀ f ∈ S, f.top → alt (d+2) y f.faces = 0) :
    ∀ f ∈ S, y f = 0 := by
  intro f hf
  have hv := h.good _ hf
  induction hv with
  | nil => exact hy
  | old i => exact ho i
  | prim x hx => exact hp x hx hf
  | double i x =>
    have he := hc _ hf trivial
    rw [faces,alt_triangle y hy _ i.isLt] at he
    rw [← sign_cancel i.val (y _),he,smul_zero]
  | horn u x ch _ _ ih =>
    have he : alt (d+2) y (faces (horn u x ch)) = ((-1:ℤ)^u.val) • y (horn u x ch) := by
      unfold alt
      rw [Finset.sum_eq_single_of_mem u.val (Finset.mem_range.mpr u.isLt)]
      · simp [faces]
      · intro j hj hn
        have hj' := Finset.mem_range.mp hj
        have hm := h.high _ hf j (by omega)
        simp only [faces,if_neg hn] at hm ⊢
        rw [ih j (by omega) hn hm,smul_zero]
    have he' := (he.symm.trans (hc _ hf trivial))
    rw [← sign_cancel u.val (y _),he',smul_zero]

theorem Ready.solve_middle (y : Fr d n → A) (hy : y 0 = 0)
    (v : Fin n → A) (hv : ∀ i, alt (d+1) (lift0 v) (B i) = y (.old i))
    (hc : ∀ f ∈ S, f.top → alt (d+2) y f.faces = 0) :
    ∀ f ∈ S, alt (d+1) (Term.solve v y) (row B f) = y f := by
  let e := Term.solve v y
  let a := fun f => alt (d+1) e (row B f)
  suffices ∀ f ∈ S, a f - y f = 0 from fun f hf => sub_eq_zero.mp (this f hf)
  apply h.vanish (fun f => a f - y f)
  · have he : e 0 = 0 := rfl
    change alt _ e (0 : ℕ → Term d n) - y 0 = 0
    simp [alt,hy,he]
  · intro i
    rw [sub_eq_zero,← hv]
    have he (j : ℕ) : e (row B (.old i) j) = lift0 v (B i j) := by
      simp only [row]
      cases (B i j) <;> rfl
    simp only [a,alt,he]
  · intro x hx _
    exact sub_eq_zero.mpr (Term.solve_defining _ _ _ hx)
  · intro f hf ht
    have he : alt (d+2) a f.faces = 0 :=
      twice_zero _ (compatible f (h.good _ hf)) e
    rw [alt_sub,he,hc _ hf ht,sub_zero]

theorem Ready.ev_on (v : Fin n → A) (hv : ∀ i, alt (d+1) (lift0 v) (B i) = 0) :
    ∀ f ∈ S, alt (d+1) (Term.ev v) (row B f) = 0 := by
  have he : Term.solve v (0 : Fr d n → A) = Term.ev v := by
    funext x
    induction x with
    | nil | old => rfl
    | add i a b ha hb => simp [Term.solve,Term.ev,ha,hb]
    | neg i a ha => simp [Term.solve,Term.ev,ha]
  rw [← he]
  exact h.solve_middle 0 rfl v hv (by simp [alt])

theorem Ready.unique (e : Term d n → A) (hz : e 0 = 0)
    (hc : ∀ f ∈ S, alt (d+1) e (row B f) = 0) :
    ∀ x, Has S x → e x = Term.ev (fun i => e (.old i)) x := by
  intro x
  induction x with
  | nil => exact fun _ => hz
  | old => exact fun _ => rfl
  | add i a c ha hc' =>
    intro hx
    have hm := hx trivial
    have he := hc _ hm
    rw [row,Term.defining,alt_short e hz _ (by omega)] at he
    have hb := h.low _ hm i.val (by omega)
    have hf := h.low _ hm (i.val+2) (by omega)
    simp [row,Term.defining,three,four] at hb hf
    have hh := congrArg (fun t : A => ((-1:ℤ)^i.val) • t) he
    simp only [sign_cancel,smul_zero] at hh
    rw [Term.ev,← ha hb,← hc' hf]
    calc
      _ = e a + e c - (e a - e (.add i a c) + e c) := by abel
      _ = _ := by rw [hh,sub_zero]
  | neg i a ha =>
    intro hx
    have hm := hx trivial
    have he := hc _ hm
    rw [row,Term.defining,alt_short e hz _ (by omega),hz,sub_zero] at he
    have hb := h.low _ hm (i.val+2) (by omega)
    simp [row,Term.defining,three,four] at hb
    have hh := congrArg (fun t : A => ((-1:ℤ)^i.val) • t) he
    simp only [sign_cancel,smul_zero] at hh
    rw [Term.ev,← ha hb]
    exact eq_neg_of_add_eq_zero_left hh

end Fr
end OMA.Aux_S_mo_364725.Horn

/-! ## 6. A separate attachment for each cyclic factor

For a generator g of order t, derive the singleton list for the term t·g.
Introduce a new singleton cell U for g and propagate it through the t
additions, ending at the previously derived singleton for t·g. In cochains
the successive equations leave one residual value killed by t. Divisibility
solves arbitrary top assignments over ℚ/ℤ. The structure theorem for finite
abelian groups lets us adjust the old cochain to absorb all residuals at
once. Cells from distinct attachments share only their old coordinates.
-/
namespace OMA.Aux_S_mo_364725.Horn
variable {A : Type} [AddCommGroup A] {d n : ℕ} {B : Base n}

def idx (hd : 3 ≤ d) : Fin (d-1) := ⟨0,by omega⟩

def mult (hd : 3 ≤ d) (g : Term d n) : ℕ → Term d n
  | 0 => 0
  | k+1 => .add (idx hd) (mult hd g k) g

theorem ev_mult (hd : 3 ≤ d) (v : Fin n → A) (g : Term d n) (k : ℕ) :
    Term.ev v (mult hd g k) = k • Term.ev v g := by
  induction k with
  | zero => simp [mult]
  | succ k ih => simp [mult,Term.ev,ih,add_nsmul]

inductive Mid (d n : ℕ) where
  | base (f : Fr d n)
  | aux (k : ℕ)

instance : Zero (Mid d n) := ⟨Mid.base 0⟩

structure Arm (d : ℕ) (B : Base n) where
  hd : 3 ≤ d
  g : Term d n
  t : ℕ
  ht : 0 < t
  S : Finset (Fr d n)
  ready : Fr.Ready B S
  hg : Fr.Has S g
  hm : ∀ k, k ≤ t → Fr.Has S (mult hd g k)
  fin : Fr d n
  hfin : fin ∈ S
  hrow : ∀ j, j ≤ d → Fr.row B fin j = three 0 (mult hd g t) 0 0 j

namespace Arm

theorem exists_arm (hd : 3 ≤ d) (B : Base n) (g : Term d n) (t : ℕ) (ht : 0 < t)
    (h : ∀ (A : Type) [AddCommGroup A] (v : Fin n → A),
      (∀ j, alt (d+1) (lift0 v) (B j) = 0) → t • Term.ev v g = 0) :
    ∃ a : Arm d B, a.g = g ∧ a.t = t := by
  obtain ⟨f,hf,hf'⟩ := known_unit hd B (mult hd g t) (by
    intro A ha v hv
    rw [ev_mult,h A v hv])
  obtain ⟨S,hs⟩ := Fr.base_ready (d:=d) B
  obtain ⟨T,_,hT,hg⟩ := hs.term g
  obtain ⟨U,hU,hu,hm⟩ := hT.batch (fun k V => Fr.Has V (mult hd g k))
    (fun _ _ _ h => Fr.Has.mono h) (t+1) (fun j _ _ hv => hv.term _)
  obtain ⟨V,hV,hv,hfV⟩ := hu.frame hf
  exact ⟨⟨hd,g,t,ht,V,hv,Fr.Has.mono (hU.trans hV) hg,
    fun k hk => Fr.Has.mono hV (hm k (by omega)),f,hfV,hf'⟩,rfl,rfl⟩

variable (a : Arm d B)
def seq (k : ℕ) := mult a.hd a.g k
def add (k : ℕ) : Fr d n := .prim (a.seq (k+1))
def U (k : ℕ) : Mid d n := if k=0 then 0 else if k=a.t then .base a.fin else .aux k
def P : Mid d n → ℕ → Term d n
  | .base f => Fr.row B f
  | .aux k => three 0 (if k=0 then a.g else a.seq k) 0 0
def Q : Mid d n → ℕ → Mid d n
  | .base f => fun j => .base (f.faces j)
  | .aux k => four 0 (.base (a.add k)) (a.U k) (a.U (k+1)) (.aux 0)
def mid : Mid d n → Prop
  | .base f => f ∈ a.S
  | .aux k => k < a.t
def top : Mid d n → Prop
  | .base f => f ∈ a.S ∧ f.top
  | .aux k => k < a.t

theorem add_mem (k : ℕ) (hk : k < a.t) : a.add k ∈ a.S := a.hm _ hk trivial

theorem mid_nil : a.mid 0 := a.ready.nil
theorem mid_u (k : ℕ) (hk : k ≤ a.t) : a.mid (a.U k) := by
  unfold U
  split
  · exact a.mid_nil
  split
  · exact a.hfin
  · exact show k < a.t by omega

theorem pu (k j : ℕ) (hj : j ≤ d) : a.P (a.U k) j = three 0 (a.seq k) 0 0 j := by
  unfold U
  split
  · next hk =>
      subst k
      simp only [P,Fr.row,seq,mult,three,four,Pi.zero_apply]
      split_ifs <;> rfl
  split
  · next hk => subst k; exact a.hrow j hj
  · next hk _ => simp [P,hk]

theorem low (f : Mid d n) (hf : a.mid f) (j : ℕ) (hj : j ≤ d) : Fr.Has a.S (a.P f j) := by
  cases f with
  | base f => exact a.ready.low _ hf j hj
  | aux k =>
    change k < a.t at hf
    simp only [P,three,four]
    split_ifs <;> first | exact a.hg | exact a.hm k hf.le | exact fun h => False.elim h

theorem high (f : Mid d n) (hf : a.top f) (j : ℕ) (hj : j ≤ d+1) : a.mid (a.Q f j) := by
  cases f with
  | base f => exact a.ready.high _ hf.1 j hj
  | aux k =>
    change k < a.t at hf
    simp only [Q,four]
    split_ifs
    · exact a.add_mem k hf
    · exact a.mid_u k hf.le
    · exact a.mid_u (k+1) hf
    · exact a.ht
    · exact a.mid_nil

theorem p_add (k : ℕ) : Fr.row B (a.add k) = three 0 (a.seq k) (a.seq (k+1)) a.g := rfl

theorem compatible (f : Mid d n) (hf : a.top f) : Fits d (fun j => a.P (a.Q f j)) := by
  cases f with
  | base f => exact Fr.compatible f (a.ready.good f hf.1)
  | aux k =>
    let m := quad 0 (a.seq k) (a.seq (k+1)) a.g 0 0 0
    have he (i j : ℕ) (hj : j ≤ d) : a.P (a.Q (.aux k) i) j = m i j := by
      simp only [Q,four,m,quad]
      split_ifs
      · exact congrFun (a.p_add k) j
      · exact a.pu k _ hj
      · exact a.pu _ _ hj
      · rfl
      · rfl
    intro i j hij hj
    dsimp only
    rw [he i (j-1) (by omega),he j i (by omega)]
    exact quad_fits (d:=d) _ _ _ _ _ _ _ i j hij hj

theorem prop_eq (y : Mid d n → A) (hy : y 0 = 0) (k : ℕ) :
    alt (d+2) y (a.Q (.aux k)) =
      y (.base (a.add k)) - y (a.U k) + y (a.U (k+1)) - y (.aux 0) := by
  have hd := a.hd
  have he : alt (d+2) y (a.Q (.aux k)) = alt 4 y (a.Q (.aux k)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi h
    have hi' : 4 ≤ i := by simp at h; omega
    have hq : a.Q (.aux k) i = 0 := by simp only [Q,four]; split_ifs <;> first | rfl | omega
    rw [hq,hy,smul_zero]
  rw [he]
  simp [alt,Finset.sum_range_succ,Q,four,sub_eq_add_neg]

theorem u_zero : a.U 0 = 0 := by simp [U]
theorem u_last : a.U a.t = .base a.fin := by simp [U,a.ht.ne']

end Arm
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
abbrev Chr := AddCircle (1 : ℚ)
variable {A : Type} [AddCommGroup A] {d n : ℕ} {B : Base n}
namespace Arm
variable (a : Arm d B)

theorem prop_rec (y : Mid d n → A) (hy : y 0 = 0)
    (hb : ∀ f ∈ a.S, y (.base f) = 0)
    (hc : ∀ f, a.top f → alt (d+2) y (a.Q f) = 0) :
    ∀ k, k ≤ a.t → y (a.U k) = k • y (.aux 0) := by
  intro k
  induction k with
  | zero => simp [a.u_zero,hy]
  | succ k ih =>
    intro hk
    have hh := hc (.aux k) hk
    rw [a.prop_eq y hy,hb _ (a.add_mem k hk),ih (by omega),sub_eq_zero,zero_sub] at hh
    rw [succ_nsmul]
    exact neg_add_eq_iff_eq_add.mp hh

theorem period (y : Mid d n → A) (hy : y 0 = 0)
    (hb : ∀ f ∈ a.S, y (.base f) = 0)
    (hc : ∀ f, a.top f → alt (d+2) y (a.Q f) = 0) :
    a.t • y (.aux 0) = 0 := by
  rw [← a.prop_rec y hy hb hc a.t le_rfl,a.u_last,hb _ a.hfin]

theorem all_zero (y : Mid d n → A) (hy : y 0 = 0)
    (hb : ∀ f ∈ a.S, y (.base f) = 0)
    (hc : ∀ f, a.top f → alt (d+2) y (a.Q f) = 0) (hu : y (.aux 0) = 0) :
    ∀ f, a.mid f → y f = 0 := by
  intro f hf
  cases f with
  | base f => exact hb f hf
  | aux k =>
    change k < a.t at hf
    by_cases hk : k=0
    · exact hk.symm ▸ hu
    simpa [U,hk,hf.ne,hu] using a.prop_rec y hy hb hc k hf.le

def δ (e : Term d n → A) (f : Mid d n) := alt (d+1) e (a.P f)

theorem δ_zero (e : Term d n → A) (he : e 0 = 0) : a.δ e 0 = 0 := by
  change alt (d+1) e (0 : ℕ → Term d n) = 0
  simp [alt,he]

theorem δ_aux (e : Term d n → A) (he : e 0 = 0) : a.δ e (.aux 0) = e a.g := by
  have hd := a.hd
  exact alt_unit e he (by omega) _

theorem δ_cycle (e : Term d n → A) (f : Mid d n) (hf : a.top f) :
    alt (d+2) (a.δ e) (a.Q f) = 0 :=
  twice_zero _ (a.compatible f hf) e

theorem middle (y : Mid d n → A) (hy : y 0 = 0)
    (v : Fin n → A) (hv : ∀ j, alt (d+1) (lift0 v) (B j) = y (.base (.old j)))
    (hc : ∀ f, a.top f → alt (d+2) y (a.Q f) = 0) :
    ∃ e : Term d n → A, e 0 = 0 ∧ (∀ j, e (.old j) = v j) ∧
      (∀ f ∈ a.S, a.δ e (.base f) = y (.base f)) ∧
      a.t • (y (.aux 0) - e a.g) = 0 := by
  let e := Term.solve v (fun f => y (.base f))
  have h0 : e 0 = 0 := rfl
  have hb : ∀ f ∈ a.S, a.δ e (.base f) = y (.base f) :=
    a.ready.solve_middle _ hy v hv (fun f hf ht => hc (.base f) ⟨hf,ht⟩)
  refine ⟨e,h0,fun _ => rfl,hb,?_⟩
  rw [← a.δ_aux e h0]
  apply a.period (fun f => y f - a.δ e f)
  · rw [hy,a.δ_zero _ h0,sub_zero]
  · intro f hf
    rw [hb _ hf,sub_self]
  · intro f hf
    rw [alt_sub,hc _ hf,a.δ_cycle e _ hf,sub_zero]

theorem adjust (y : Mid d n → A) (hy : y 0 = 0)
    (hc : ∀ f, a.top f → alt (d+2) y (a.Q f) = 0)
    (e : Term d n → A) (he : e 0 = 0)
    (hb : ∀ f ∈ a.S, a.δ e (.base f) = y (.base f))
    (v : Fin n → A) (hv : ∀ j, alt (d+1) (lift0 v) (B j) = 0)
    (hu : Term.ev v a.g = y (.aux 0) - e a.g) :
    ∀ f, a.mid f → a.δ (e + Term.ev v) f = y f := by
  let w := e + Term.ev (d:=d) v
  have hw : w 0 = 0 := by simp [w,he]
  suffices ∀ f, a.mid f → a.δ w f - y f = 0 from fun f hf => sub_eq_zero.mp (this f hf)
  apply a.all_zero (fun f => a.δ w f - y f)
  · rw [hy,a.δ_zero w hw,sub_zero]
  · intro f hf
    have hm : a.δ w (.base f) = a.δ e (.base f) + a.δ (Term.ev v) (.base f) := by
      simp [δ,alt,w,smul_add,Finset.sum_add_distrib]
    rw [hm,hb _ hf,show a.δ (Term.ev v) (.base f) = 0 from a.ready.ev_on v hv f hf,
      add_zero,sub_self]
  · intro f hf
    rw [alt_sub,hc _ hf,a.δ_cycle w _ hf,sub_zero]
  · rw [a.δ_aux w hw]
    simp [w,hu]

theorem top_surj (z : Mid d n → Chr) :
    ∃ y : Mid d n → Chr, y 0 = 0 ∧ (∀ j, y (.base (.old j)) = 0) ∧
      ∀ f, a.top f → alt (d+2) y (a.Q f) = z f := by
  let b := Fr.solveTop (fun f => z (.base f))
  let r (k : ℕ) := ∑ i ∈ Finset.range k, (z (.aux i) - b (a.add i))
  obtain ⟨u,hu⟩ : ∃ u : Chr, a.t • u = b a.fin - r a.t := by
    exact ⟨DivisibleBy.div _ (a.t:ℤ),by
      simpa using (DivisibleBy.div_cancel (b a.fin - r a.t)
        (show (a.t:ℤ) ≠ 0 by exact_mod_cast a.ht.ne'))⟩
  let y : Mid d n → Chr := fun f => match f with
    | .base j => b j
    | .aux k => if k=0 then u else r k + k • u
  have hy : y 0 = 0 := rfl
  have he (k : ℕ) : y (a.U k) = r k + k • u := by
    unfold U
    split
    · next hk => subst k; simp [hy,r]
    split
    · next hk => subst k; change b _ = _; rw [hu]; abel
    · next hk _ => simp [y,hk]
  refine ⟨y,hy,fun _ => rfl,?_⟩
  intro f hf
  cases f with
  | base f => exact Fr.solve_top (fun f => z (.base f)) f hf.2
  | aux k =>
    rw [a.prop_eq y hy,he,he,show y (.base (a.add k)) = b (a.add k) from rfl,
      show y (.aux 0) = u from rfl,succ_nsmul]
    simp only [r,Finset.sum_range_succ]
    abel

end Arm
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {A G : Type} [AddCommGroup A] [AddCommGroup G] {d n : ℕ} {B : Base n}
noncomputable section

theorem ev_map (v : Fin n → G) (φ : G →+ A) (x : Term d n) :
    Term.ev (fun j => φ (v j)) x = φ (Term.ev v x) := by
  induction x with
  | nil => exact (map_zero _).symm
  | old => rfl
  | neg _ _ ih => simp [Term.ev,ih]
  | add _ _ _ ih ih' => simp [Term.ev,ih,ih']

theorem lift_map (v : Fin n → G) (φ : G →+ A) (x : Option (Fin n)) :
    lift0 (fun j => φ (v j)) x = φ (lift0 v x) := by
  cases x with
  | none => exact (map_zero _).symm
  | some => rfl

abbrev Vec (n : ℕ) := Fin n → ℤ
def N (d : ℕ) (B : Base n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => alt (d+1) (lift0 (Pi.basisFun ℤ (Fin n))) (B j) i)

theorem Ncol (d : ℕ) (B : Base n) (φ : Vec n →+ A) (j : Fin n) :
    alt (d+1) (lift0 (fun i => φ ((Pi.basisFun ℤ (Fin n)) i))) (B j) =
    φ ((N d B).mulVecLin ((Pi.basisFun ℤ (Fin n)) j)) := by
  rw [Matrix.mulVecLin_apply,Pi.basisFun_apply,Matrix.mulVec_single_one]
  rw [show (lift0 (fun i => φ ((Pi.basisFun ℤ (Fin n)) i))) =
    (fun x => φ (lift0 (Pi.basisFun ℤ (Fin n)) x)) from
      funext (lift_map _ φ),alt_map]
  rfl

theorem det_of_rank (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ((Int.castRingHom ℚ).mapMatrix M).rank = n) : M.det ≠ 0 := by
  let Q := (Int.castRingHom ℚ).mapMatrix M
  have hr : LinearMap.range Q.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi,Fintype.card_fin]; exact h)
  have hu : IsUnit Q := Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hr)
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  intro he
  apply hn
  rw [show Q = _ from rfl,← RingHom.map_det,he,map_zero]

theorem Ninj (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det ≠ 0) :
    Function.Injective M.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change M.mulVec x = 0 at hx
  have he := congrArg M.adjugate.mulVec hx
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_zero] at he
  exact (smul_eq_zero.mp he).resolve_left h

theorem Nfinite (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det ≠ 0) :
    Finite (Vec n ⧸ LinearMap.range M.mulVecLin) := by
  let L := LinearMap.range M.mulVecLin
  let : AddGroup.FG (Vec n ⧸ L) := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro g
  obtain ⟨x,rfl⟩ := L.mkQ_surjective g
  apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
  refine ⟨M.det,h,?_⟩
  rw [← map_zsmul]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  refine ⟨M.adjugate.mulVec x,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec,Matrix.one_mulVec]

def Rel (d : ℕ) (B : Base n) (v : Fin n → A) := ∀ j, alt (d+1) (lift0 v) (B j) = 0

theorem Rel.map {v : Fin n → G} (h : Rel d B v) (φ : G →+ A) :
    Rel d B (fun j => φ (v j)) := by
  intro j
  rw [show lift0 (fun i => φ (v i)) = (fun x => φ (lift0 v x)) from
    funext (lift_map v φ),alt_map,h,map_zero]

theorem solve_old (h : (N d B).det ≠ 0) (w : Fin n → Chr) :
    ∃ v : Fin n → Chr, ∀ j, alt (d+1) (lift0 v) (B j) = w j := by
  let b := Pi.basisFun ℤ (Fin n)
  obtain ⟨φ,hφ⟩ := CharacterModule.dual_surjective_of_injective _ (Ninj _ h)
    ((b.constr ℤ w).toAddMonoidHom)
  refine ⟨fun i => φ (b i),fun j => ?_⟩
  refine (Ncol d B φ j).trans ?_
  have he := DFunLike.congr_fun hφ (b j)
  exact he.trans (b.constr_basis ℤ w j)

structure Presents (d : ℕ) (B : Base n) (v : Fin n → G) : Prop where
  rel : Rel d B v
  covers : Function.Surjective (Term.ev (d:=d) v)
  lift (A : Type) [AddCommGroup A] (u : Fin n → A) :
    Rel d B u → ∃ φ : G →+ A, ∀ j, φ (v j) = u j

theorem presents (hd : 3 ≤ d) (h : (N d B).det ≠ 0) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (v : Fin n → G), Presents d B v := by
  let L := LinearMap.range (N d B).mulVecLin
  let G := Vec n ⧸ L
  let b := Pi.basisFun ℤ (Fin n)
  let v := fun i => L.mkQ (b i)
  refine ⟨G,inferInstance,Nfinite _ h,v,?_,?_,?_⟩
  · intro j
    change alt (d+1) (lift0 (fun i => L.mkQ.toAddMonoidHom (b i))) (B j) = 0
    rw [Ncol]
    apply (LinearMap.mem_ker (f:=L.mkQ)).mp
    rw [Submodule.ker_mkQ]
    exact ⟨_,rfl⟩
  · let H : AddSubgroup G := {
      carrier := Set.range (Term.ev (d:=d) v)
      zero_mem' := ⟨0,rfl⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨.add (idx hd) x y,rfl⟩
      neg_mem' := by
        rintro _ ⟨x,rfl⟩
        exact ⟨.neg (idx hd) x,rfl⟩ }
    intro x
    obtain ⟨y,rfl⟩ := L.mkQ_surjective x
    change L.mkQ y ∈ H
    rw [← b.sum_repr y,map_sum]
    apply H.sum_mem
    intro j _
    rw [map_zsmul]
    exact H.zsmul_mem (show v j ∈ H from ⟨.old j,rfl⟩) _
  · intro A ha u hu
    let f := b.constr ℤ u
    have he : f.comp (N d B).mulVecLin = 0 := by
      apply b.ext
      intro j
      change f.toAddMonoidHom ((N d B).mulVecLin (b j)) = 0
      rw [← Ncol]
      have hf : (fun i => f.toAddMonoidHom (b i)) = u := funext (b.constr_basis ℤ u)
      rw [hf]
      exact hu j
    have hker : L ≤ LinearMap.ker f := by
      rintro _ ⟨y,rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun he y)
    exact ⟨(L.liftQ f hker).toAddMonoidHom,b.constr_basis ℤ u⟩
end
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {A G : Type} [AddCommGroup A] [AddCommGroup G] {d n : ℕ} {B : Base n}
variable {I : Type} [Fintype I]
noncomputable section

theorem zmodHom (n : ℕ) (a : A) (ha : n • a = 0) :
    ∃ φ : ZMod n →+ A, φ 1 = a := by
  let f : { f : ℤ →+ A // f (↑n) = 0 } := ⟨zmultiplesHom A a,by
    simp only [zmultiplesHom_apply,natCast_zsmul,ha]⟩
  refine ⟨ZMod.lift n f,?_⟩
  simpa [f] using ZMod.lift_coe n f 1

def unitVec [DecidableEq I] (t : I → ℕ) (i : I) : (j : I) → ZMod (t j) :=
  Pi.single i 1

omit [Fintype I] in
theorem killVec [DecidableEq I] (t : I → ℕ) (i : I) : t i • unitVec t i = 0 := by
  unfold unitVec
  rw [← Pi.single_smul]
  simp [nsmul_eq_mul]

theorem vecExt [DecidableEq I] (t : I → ℕ)
    (φ : ((j : I) → ZMod (t j)) →+ A) (h : ∀ i, φ (unitVec t i) = 0) (x) :
    φ x = 0 := by
  rw [← Finset.univ_sum_single x,map_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (x i)
  have he : Pi.single (M:=fun j => ZMod (t j)) i (x i) = b • unitVec t i := by
    unfold unitVec
    rw [← Pi.single_smul,zsmul_eq_mul,mul_one,hb]
  rw [he,map_zsmul,h,smul_zero]

theorem vecOnto [DecidableEq I] (t : I → ℕ) (w : I → A) (hw : ∀ i, t i • w i = 0) :
    ∃ φ : ((j : I) → ZMod (t j)) →+ A, ∀ i, φ (unitVec t i) = w i := by
  choose f hf using fun i => zmodHom _ _ (hw i)
  let φ : ((j : I) → ZMod (t j)) →+ A := {
    toFun x := ∑ i, f i (x i)
    map_zero' := by simp
    map_add' := by intros; simp [Finset.sum_add_distrib] }
  refine ⟨φ,fun i => ?_⟩
  change (∑ j, f j (unitVec t i j)) = _
  rw [Finset.sum_eq_single i]
  · simp [unitVec,hf]
  · intro j _ h
    simp [unitVec,h]
  · simp

structure Family (I : Type) (d : ℕ) (B : Base n) where
  arm : I → Arm d B
  prime : I → Nat.Primes
  power : ∀ i, ∃ k : ℕ, (arm i).t = (prime i).val ^ k
  det : (N d B).det ≠ 0
  ext (A : Type) [AddCommGroup A] (w : Fin n → A) :
    Rel d B w → (∀ i, Term.ev w (arm i).g = 0) → ∀ j, w j = 0
  onto (A : Type) [AddCommGroup A] (y : I → A) :
    (∀ i, (arm i).t • y i = 0) → ∃ w : Fin n → A, Rel d B w ∧
      ∀ i, Term.ev w (arm i).g = y i

theorem family (hd : 3 ≤ d) (h : (N d B).det ≠ 0) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Family I d B) := by
  classical
  obtain ⟨G,hG,hfin,v,hv⟩ := presents hd h
  obtain ⟨I,hI,p,hp,k,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let t (i : I) := p i ^ k i
  let f : G ≃+ ((j : I) → ZMod (t j)) := e.trans (DirectSum.addEquivProd _)
  choose g hg using fun i => hv.covers (f.symm (unitVec t i))
  have hk (i : I) (A : Type) [AddCommGroup A] (w : Fin n → A) (hw : Rel d B w) :
      t i • Term.ev w (g i) = 0 := by
    obtain ⟨φ,hφ⟩ := hv.lift A w hw
    rw [← funext hφ,ev_map,hg,← map_nsmul,← map_nsmul,killVec,map_zero,map_zero]
  choose a ha ht using fun i => Arm.exists_arm hd B (g i) (t i)
    (pow_pos (hp i).pos _) (hk i)
  refine ⟨I,hI,⟨a,fun i => ⟨p i,hp i⟩,fun i => ⟨k i,ht i⟩,h,?_,?_⟩⟩
  · intro A hA w hw hs j
    obtain ⟨φ,hφ⟩ := hv.lift A w hw
    have he : ∀ i, (φ.comp f.symm.toAddMonoidHom) (unitVec t i) = 0 := by
      intro i
      have h₁ := hs i
      rw [ha,← funext hφ,ev_map,hg] at h₁
      exact h₁
    have h0 := vecExt t _ he (f (v j))
    simpa [hφ] using h0
  · intro A hA y hy
    obtain ⟨φ,hφ⟩ := vecOnto t y (by intro i; rw [← ht]; exact hy i)
    refine ⟨fun j => (φ.comp f.toAddMonoidHom) (v j),hv.rel.map _,fun i => ?_⟩
    rw [ha,ev_map,hg]
    simp [hφ]

namespace Family
variable (F : Family I d B)

omit [Fintype I] in
theorem prime_vanish (q : Nat.Primes) (hq : ∀ x : A, q.val • x = 0)
    (v : Fin n → A) (hv : Rel d B v) (i : I) (hi : F.prime i ≠ q) :
    Term.ev v (F.arm i).g = 0 := by
  let a := F.arm i
  have hm := a.ready.ev_on v hv a.fin a.hfin
  have he : alt (d+1) (Term.ev v) (Fr.row B a.fin) =
      alt (d+1) (Term.ev v) (three 0 (mult a.hd a.g a.t) 0 0) := by
    unfold alt
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [a.hrow j (by simpa using Finset.mem_range.mp hj)]
  rw [he,alt_unit _ rfl (by have := a.hd; omega),ev_mult] at hm
  have hc : Nat.Coprime a.t q.val := by
    obtain ⟨k,hk⟩ := F.power i
    rw [show a.t = _ from hk]
    exact (Nat.coprime_primes (F.prime i).property q.property |>.mpr
      (fun h => hi (Subtype.ext h))).pow_left _
  have hdv := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hq _))
  rw [hc.gcd_eq_one,Nat.dvd_one,AddMonoid.addOrderOf_eq_one_iff] at hdv
  exact hdv

end Family
end
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {A : Type} [AddCommGroup A] {d n : ℕ} {B : Base n}
variable {I : Type}
open Classical
noncomputable section

abbrev Low (I : Type) (d n : ℕ) := Option I × Term d n
abbrev Middle (I : Type) (d n : ℕ) := Option I × Mid d n
abbrev High (I : Type) (d n : ℕ) := I × Mid d n

def Mid.privateF : Mid d n → Prop
  | .base .nil | .base (.old _) => False
  | _ => True

def eName (i : Option I) (x : Term d n) : Low I d n := (if x.privateE then i else none,x)
def fName (i : Option I) (x : Mid d n) : Middle I d n := (if x.privateF then i else none,x)
def oldE (j : Fin n) : Low I d n := (none,.old j)
def oldF (j : Fin n) : Middle I d n := (none,.base (.old j))
def e0 : Low I d n := (none,0)
def f0 : Middle I d n := (none,0)
theorem en0 (i : Option I) : eName (d:=d) (n:=n) i 0 = e0 := by
  simp [eName,e0,show ¬ (0 : Term d n).privateE from id]
theorem fn0 (i : Option I) : fName (d:=d) (n:=n) i 0 = f0 := by
  simp [fName,f0,show ¬ (0 : Mid d n).privateF from id]
theorem enold (i : Option I) (j : Fin n) : eName (d:=d) i (.old j) = oldE j := by
  simp [eName,oldE,Term.privateE]
theorem fnold (i : Option I) (j : Fin n) : fName (d:=d) i (.base (.old j)) = oldF j := by
  simp [fName,oldF,Mid.privateF]

namespace Family
variable (H : Family I d B)

def lo (e : Low I d n) := e = e0 ∨ (∃ j, e = oldE j) ∨
  ∃ i : I, ∃ x, Fr.Has (H.arm i).S x ∧ e = eName (some i) x

def mi (f : Middle I d n) := f = f0 ∨ (∃ j, f = oldF j) ∨
  ∃ i : I, ∃ x, (H.arm i).mid x ∧ f = fName (some i) x

def hi (z : High I d n) := (H.arm z.1).top z.2

def p (f : Middle I d n) (j : ℕ) : Low I d n :=
  match f.1 with
  | none => match f.2 with
    | .base g => eName none (Fr.row B g j)
    | _ => e0
  | some i => eName (some i) ((H.arm i).P f.2 j)

def q (z : High I d n) (j : ℕ) : Middle I d n :=
  fName (some z.1) ((H.arm z.1).Q z.2 j)

theorem p0 (j : ℕ) : H.p f0 j = e0 := en0 none
theorem pold (k : Fin n) (j : ℕ) :
    H.p (oldF k) j = (none,Term.gen (B k j)) := by
  change eName none (Term.gen (B k j)) = _
  simp [eName]

theorem p_local (i : I) (x : Mid d n) (j : ℕ) :
    H.p (fName (some i) x) j = eName (some i) ((H.arm i).P x j) := by
  by_cases hx : x.privateF
  · simp [fName,hx,p]
  cases x with
  | aux => exact (hx trivial).elim
  | base f =>
    cases f with
    | nil =>
      change H.p (fName (some i) 0) j = eName (some i) 0
      rw [fn0,H.p0,en0]
    | old k =>
      rw [fnold,H.pold]
      change _ = eName (some i) (Term.gen (B k j))
      cases B k j with
      | none => exact (en0 _).symm
      | some => exact (enold _ _).symm
    | _ => exact (hx trivial).elim

theorem plow (f : Middle I d n) (hf : H.mi f) (j : ℕ) (hj : j ≤ d) : H.lo (H.p f j) := by
  rcases hf with rfl|⟨k,rfl⟩|⟨i,x,hx,rfl⟩
  · exact Or.inl (H.p0 j)
  · rw [H.pold]
    cases B k j with
    | none => exact Or.inl rfl
    | some l => exact Or.inr (Or.inl ⟨l,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,_,(H.arm i).low x hx j hj,H.p_local i x j⟩)

theorem qmid (z : High I d n) (hz : H.hi z) (j : ℕ) (hj : j ≤ d+1) : H.mi (H.q z j) :=
  Or.inr (Or.inr ⟨z.1,_,(H.arm z.1).high z.2 hz j hj,rfl⟩)

theorem fit (z : High I d n) (hz : H.hi z) :
    Fits d (fun j => H.p (H.q z j)) := by
  intro i j hij hj
  simp only [q,p_local]
  exact congrArg (eName _) ((H.arm z.1).compatible z.2 hz i j hij hj)

theorem finite_lo [Fintype I] : (Set.ofPred H.lo).Finite := by
  let P (i : I) (f : Fr d n) : Low I d n := match f with
    | .prim x => eName (some i) x
    | _ => e0
  have hs := (Set.finite_singleton (e0 : Low I d n)).union
    ((Set.finite_range oldE).union (Set.finite_iUnion fun i =>
      ((H.arm i).S.finite_toSet.image (P i))))
  apply hs.subset
  rintro e (he|⟨j,rfl⟩|⟨i,x,hx,rfl⟩)
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨j,rfl⟩)
  by_cases h : x.privateE
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i,.prim x,hx h,rfl⟩))
  cases x with
  | nil => exact Or.inl (en0 _)
  | old j => exact Or.inr (Or.inl ⟨j,(enold _ _).symm⟩)
  | _ => exact (h trivial).elim

theorem finite_mi [Fintype I] : (Set.ofPred H.mi).Finite := by
  let T (i : I) := ((H.arm i).S.image Mid.base) ∪
    ((Finset.range (H.arm i).t).image Mid.aux)
  have hs := (Set.finite_singleton (f0 : Middle I d n)).union
    ((Set.finite_range oldF).union (Set.finite_iUnion fun i =>
      ((T i).finite_toSet.image (fName (some i)))))
  apply hs.subset
  rintro f (he|⟨j,rfl⟩|⟨i,x,hx,rfl⟩)
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨j,rfl⟩)
  refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i,x,?_,rfl⟩))
  cases x with
  | base f => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  | aux k => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx))

theorem finite_hi [Fintype I] : (Set.ofPred H.hi).Finite := by
  let T (i : I) := ((H.arm i).S.image Mid.base) ∪
    ((Finset.range (H.arm i).t).image Mid.aux)
  apply (Set.finite_iUnion (fun i => (T i).finite_toSet.image (Prod.mk i))).subset
  rintro ⟨i,x⟩ hx
  refine Set.mem_iUnion.mpr ⟨i,x,?_,rfl⟩
  cases x with
  | base f => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx.1)
  | aux k => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx))

end Family
end
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
variable {A : Type} [AddCommGroup A] {d n : ℕ} {B : Base n}
variable {I : Type}
open Classical
noncomputable section

def glue (v : Fin n → A) (w : I → Term d n → A) (e : Low I d n) : A :=
  match e.1 with
  | none => match e.2 with
    | .old j => v j
    | _ => 0
  | some i => w i e.2

theorem glue_local (v : Fin n → A) (w : I → Term d n → A)
    (hz : ∀ i, w i 0 = 0) (ho : ∀ i j, w i (.old j) = v j)
    (i : I) (x : Term d n) : glue v w (eName (some i) x) = w i x := by
  by_cases h : x.privateE
  · simp [glue,eName,h]
  cases x with
  | nil => rw [show Term.nil = (0 : Term d n) from rfl,en0,hz]; rfl
  | old j => rw [enold,ho]; rfl
  | _ => exact (h trivial).elim

namespace Family
variable (H : Family I d B)
def δE (x : Low I d n → A) (f : Middle I d n) := alt (d+1) x (H.p f)
def δF (x : Middle I d n → A) (t : High I d n) := alt (d+2) x (H.q t)

theorem old_eq (x : Low I d n → A) (hx : x e0 = 0) (j : Fin n) :
    H.δE x (oldF j) = alt (d+1) (lift0 (fun k => x (oldE k))) (B j) := by
  have he (k : ℕ) : x (H.p (oldF j) k) = lift0 (fun i => x (oldE i)) (B j k) := by
    rw [H.pold]
    cases B j k with
    | none => exact hx
    | some => rfl
  simp only [δE,alt,he]

theorem local_eq (x : Low I d n → A) (i : I) (f : Mid d n) :
    H.δE x (fName (some i) f) =
      (H.arm i).δ (fun t => x (eName (some i) t)) f := by
  simp only [δE,Arm.δ,alt,p_local]

theorem top_surj (z : High I d n → Chr) :
    ∃ y : Middle I d n → Chr, y f0 = 0 ∧ ∀ t, H.hi t → H.δF y t = z t := by
  choose y hz ho hy using fun i => (H.arm i).top_surj (fun f => z (i,f))
  let w : Middle I d n → Chr := fun f => match f.1 with
    | none => 0
    | some i => y i f.2
  have he (i : I) (f : Mid d n) : w (fName (some i) f) = y i f := by
    by_cases h : f.privateF
    · simp [w,fName,h]
    cases f with
    | aux => exact (h trivial).elim
    | base g =>
      cases g with
      | nil => change w (fName (some i) 0) = y i 0; rw [fn0,hz]; rfl
      | old j => rw [fnold,ho]; rfl
      | _ => exact (h trivial).elim
  refine ⟨w,rfl,?_⟩
  rintro ⟨i,f⟩ hf
  simpa only [δF,q,alt,he] using hy i f hf

theorem middle_exact (y : Middle I d n → Chr) (hy : y f0 = 0)
    (hc : ∀ t, H.hi t → H.δF y t = 0) :
    ∃ x : Low I d n → Chr, x e0 = 0 ∧ ∀ f, H.mi f → H.δE x f = y f := by
  obtain ⟨v,hv⟩ := solve_old H.det (fun j => y (oldF j))
  let w (i : I) (f : Mid d n) := y (fName (some i) f)
  have h0 (i : I) : w i 0 = 0 := by simp [w,fn0,hy]
  have ho (i : I) (j : Fin n) : alt (d+1) (lift0 v) (B j) = w i (.base (.old j)) := by
    simp [w,fnold,hv]
  have hd (i : I) (f : Mid d n) (hf : (H.arm i).top f) :
      alt (d+2) (w i) ((H.arm i).Q f) = 0 := hc (i,f) hf
  choose e he he' hb hu using fun i => (H.arm i).middle (w i) (h0 i) v (ho i) (hd i)
  obtain ⟨u,hrel,hg⟩ := H.onto Chr (fun i => w i (.aux 0) - e i (H.arm i).g) hu
  let r := fun i => e i + Term.ev (d:=d) u
  let x := glue (v + u) r
  have hz : x e0 = 0 := rfl
  have hx (i : I) : (fun t => x (eName (some i) t)) = r i :=
    funext (glue_local (v+u) r (by simp [r,he])
      (by intro a j; simp [r,he',Term.ev]) i)
  refine ⟨x,hz,?_⟩
  rintro f (rfl|⟨j,rfl⟩|⟨i,f,hf,rfl⟩)
  · simp [δE,alt,p0,hz,hy]
  · rw [H.old_eq x hz]
    change alt (d+1) (lift0 (v+u)) (B j) = _
    have hsum : alt (d+1) (lift0 (v+u)) (B j) = alt (d+1) (lift0 v) (B j) +
        alt (d+1) (lift0 u) (B j) := by
      have hr (k : Option (Fin n)) : lift0 (v+u) k = lift0 v k + lift0 u k := by
        cases k <;> simp [lift0]
      simp [alt,hr,smul_add,Finset.sum_add_distrib]
    rw [hsum,hv,hrel j,add_zero]
  · rw [H.local_eq,hx]
    exact (H.arm i).adjust (w i) (h0 i) (hd i) (e i) (he i) (hb i) u hrel (hg i) _ hf

theorem low_exact (x : Low I d n → A) (hx : x e0 = 0)
    (hc : ∀ f, H.mi f → H.δE x f = 0) : ∀ e, H.lo e → x e = 0 := by
  let v := fun j => x (oldE j)
  let y (i : I) := fun t => x (eName (some i) t)
  have hy (i : I) : y i 0 = 0 := by simp [y,en0,hx]
  have hr : Rel d B v := by
    intro j
    rw [show v = _ from rfl,← H.old_eq x hx]
    exact hc _ (Or.inr (Or.inl ⟨j,rfl⟩))
  have hd (i : I) (f : Mid d n) (hf : (H.arm i).mid f) :
      (H.arm i).δ (y i) f = 0 :=
    (H.local_eq x i f).symm.trans (hc _ (Or.inr (Or.inr ⟨i,f,hf,rfl⟩)))
  have hu (i : I) (t : Term d n) (ht : Fr.Has (H.arm i).S t) :
      y i t = Term.ev v t := by
    have he := (H.arm i).ready.unique (y i) (hy i)
      (fun g hg => hd i (.base g) hg) t ht
    have hv : (fun j => y i (.old j)) = v := by funext j; simp [y,v,enold]
    rw [hv] at he
    exact he
  have hz := H.ext A v hr (by
    intro i
    rw [← hu i _ (H.arm i).hg,← (H.arm i).δ_aux _ (hy i)]
    exact hd i (.aux 0) (H.arm i).ht)
  rintro e (rfl|⟨j,rfl⟩|⟨i,t,ht,rfl⟩)
  · exact hx
  · exact hz j
  · rw [show x (eName (some i) t) = _ from hu i t ht]
    clear ht
    induction t with
    | nil => rfl
    | old j => exact hz j
    | neg _ _ hi => simp [Term.ev,hi]
    | add _ _ _ h1 h2 => simp [Term.ev,h1,h2]

theorem exclude [Fintype I] (p : Nat.Primes) (hp : ∀ x : A, p.val • x = 0)
    (v : Fin n → A) (hv : Rel d B v) :
    ∃ e : Low I d n → A, e e0 = 0 ∧ (∀ j, e (oldE j) = v j) ∧
      ∀ f, H.mi f → (∀ i, f.1 = some i → H.prime i ≠ p) → H.δE e f = 0 := by
  let e : Low I d n → A := fun t => Term.ev v t.2
  have he : e e0 = 0 := rfl
  refine ⟨e,he,fun _ => rfl,?_⟩
  rintro f (rfl|⟨j,rfl⟩|⟨i,f,hf,rfl⟩) h
  · simp [δE,alt,p0,he]
  · rw [H.old_eq e he]
    exact hv j
  · rw [H.local_eq]
    change (H.arm i).δ (Term.ev v) f = 0
    cases f with
    | base b => exact (H.arm i).ready.ev_on v hv b hf
    | aux k =>
      have hn : H.prime i ≠ p := h i (by simp [fName,Mid.privateF])
      have hg := H.prime_vanish p hp v hv i hn
      have hd := (H.arm i).hd
      simp [Arm.δ,Arm.P,alt_unit (Term.ev v) (Term.ev_zero v) (show 2 ≤ d by omega),
        Arm.seq,ev_mult,hg,apply_ite (Term.ev v)]

end Family
end
end OMA.Aux_S_mo_364725.Horn

/-! ## 7. Character cochains and cancellation on ordinary simplices

A character of the integral chain group modulo boundaries restricts to a
cocycle. If this cocycle is a coboundary then it kills all cycles. Characters
separate points, so this suffices for the required integral exactness.

A matching pairs a face with the result of toggling one vertex. The priority
weakly decreases under inclusion of a subface. At equal priority the chosen
vertex agrees. Subtract coboundaries in increasing priority to make a cochain
zero on upper partners. The result for a cocycle is determined by its values
on the unpaired faces.
-/
namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
open Horn (Chr)
namespace Co
variable {m : ℕ} {A : Type} [AddCommGroup A]

abbrev Cochain (m : ℕ) (A : Type) := F m → A

def δ (f : Cochain m A) (s : F m) : A := ∑ v ∈ s, sgn s v • f (s.erase v)

def val (f : Cochain m A) (c : Ch m) : A := ∑ s, c s • f s

theorem δ_sub (f g : Cochain m A) : δ (f-g) = δ f - δ g := by
  funext s
  simp only [δ,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem δ_add (f g : Cochain m A) : δ (f+g) = δ f + δ g := by
  funext s
  simp only [δ,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem val_of_on {X : CX m} {f g : Cochain m A} (h : ∀ s ∈ X, f s = g s)
    {c : Ch m} (hc : On X c) : val f c = val g c := by
  unfold val
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases hs : s ∈ X
  · rw [h _ hs]
  simp [hc s hs]

theorem val_zero {X : CX m} {f : Cochain m A} (h : ∀ s ∈ X, f s = 0)
    {c : Ch m} (hc : On X c) : val f c = 0 := by
  rw [val_of_on (g:=0) h hc]
  simp [val]

theorem val_bd (f : Cochain m A) (c : Ch m) : val f (bd c) = val (δ f) c := by
  unfold val
  simp only [bd,δ,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1,x.2⟩) (fun x _ => ⟨x.1.erase x.2,x.2⟩) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro x hx
    have h : x.2 ∉ x.1 := by simpa using hx
    simp [h]
  · intro x hx
    have h : x.2 ∈ x.1 := by simpa using hx
    simp [h]
  · intro x hx
    have h : x.2 ∉ x.1 := by simpa using hx
    simp only [Finset.erase_insert h,mul_smul]
    rw [smul_comm]

theorem val_single (f : Cochain m A) (s : F m) :
    val f (Pi.single s 1) = f s := by
  simp [val,Pi.single_apply,ite_smul]

theorem δδ (f : Cochain m A) : δ (δ f) = 0 := by
  funext s
  rw [← val_single (δ (δ f)) s,← val_bd,← val_bd,bd_bd]
  simp [val]

theorem chr_eval (φ : Ch m →+ A) (x : Ch m) :
    val (fun s => φ (Pi.single s 1)) x = φ x := by
  unfold val
  simp_rw [← map_zsmul,← Pi.single_smul,zsmul_eq_mul,mul_one]
  simp
  rw [← map_sum,Finset.univ_sum_single]

def CoExact (X : CX m) :=
  ∀ f : Cochain m Chr, (∀ s ∈ X, δ f s = 0) →
    ∃ g : Cochain m Chr, ∀ s ∈ X, f s = δ g s

theorem integral {X : CX m} (he : CoExact X) : ExactC X := by
  intro x hx hb
  let L := LinearMap.range ((D m).comp (mask X))
  have h0 : L.mkQ x = 0 := by
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let φ : Ch m →+ Chr := c.comp L.mkQ.toAddMonoidHom
    let f := fun s => φ (Pi.single s 1)
    have hf (s : F m) (hs : s ∈ X) : δ f s = 0 := by
      have hm : On X (Pi.single s 1) := by
        intro t ht
        exact Pi.single_eq_of_ne (show t ≠ s from fun h => ht (h.symm ▸ hs)) _
      have hq : L.mkQ (bd (Pi.single s 1)) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ]
        refine ⟨Pi.single s 1,?_⟩
        rw [LinearMap.comp_apply,hm.mask_eq,D_apply]
      rw [← val_single (δ f) s,← val_bd]
      change val (fun s => φ (Pi.single s 1)) _ = _
      rw [chr_eval]
      change c (L.mkQ _) = _
      rw [hq,map_zero]
    obtain ⟨g,hg⟩ := he f hf
    change φ x = 0
    rw [← chr_eval,show (fun s => φ (Pi.single s 1)) = f from rfl,
      val_of_on hg hx,← val_bd,hb]
    simp [val]
  have hh := LinearMap.mem_ker.mpr h0
  rw [Submodule.ker_mkQ] at hh
  obtain ⟨y,hy⟩ := hh
  exact ⟨mask X y,mask_on _ _,by rw [← D_apply]; exact hy⟩
end Co
end OMA.Aux_S_mo_364725

namespace OMA.Aux_S_mo_364725.Co
open OMA.S_mo_364725
open Horn (Chr)
variable {m : ℕ} {A : Type} [AddCommGroup A]

structure Matching (X : CX m) where
  closed : Closed X
  r : F m → ℕ
  pick : F m → Option (Fin m)
  face : ∀ s t, t ∈ X → s ⊆ t → r s < r t ∨ r s = r t ∧ pick s = pick t
  up : ∀ s ∈ X, ∀ v, pick s = some v →
    insert v s ∈ X ∧ r (insert v s) = r s ∧ pick (insert v s) = some v
  down : ∀ t ∈ X, ∀ v, pick t = some v →
    r (t.erase v) = r t ∧ pick (t.erase v) = some v

namespace Matching
variable {X : CX m} (P : Matching X)
def Upper (s : F m) := ∃ v ∈ s, P.pick s = some v

def patch (k : ℕ) (f : Cochain m A) (s : F m) : A :=
  if P.r s = k then
    match P.pick s with
    | none => 0
    | some v => if v ∈ s then 0 else sgn (insert v s) v • f (insert v s)
  else 0

theorem patch_eq (k : ℕ) (f : Cochain m A) (t : F m) (ht : t ∈ X)
    (h : P.Upper t) (hk : P.r t ≤ k) :
    δ (P.patch k f) t = if P.r t = k then f t else 0 := by
  obtain ⟨v,hv,hp⟩ := h
  unfold δ
  rw [Finset.sum_eq_single_of_mem v hv]
  · obtain ⟨h1,h2⟩ := P.down _ ht _ hp
    simp only [patch,h1,h2,Finset.notMem_erase,↓reduceIte,Finset.insert_erase hv]
    split <;> simp [← mul_smul,sgn_sq]
  intro w hw hn
  have h' := P.face _ _ ht (Finset.erase_subset w t)
  rcases h' with hr|⟨hr,hp'⟩
  · simp [patch,show P.r (t.erase w) ≠ k by omega]
  · simp [patch,hp',hp,Finset.mem_erase.mpr ⟨Ne.symm hn,hv⟩]

theorem normalize (f : Cochain m A) :
    ∃ g : Cochain m A, ∀ t ∈ X, P.Upper t → (f-δ g) t = 0 := by
  have step (k : ℕ) : ∃ g : Cochain m A, ∀ t ∈ X, P.Upper t → P.r t < k → (f-δ g) t = 0 := by
    induction k with
    | zero => exact ⟨0,by intros; omega⟩
    | succ k ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨g + P.patch k (f-δ g),?_⟩
      intro t ht hu hk
      rw [δ_add,Pi.sub_apply,Pi.add_apply,P.patch_eq _ _ _ ht hu (by omega),← sub_sub]
      split
      · exact sub_self _
      rw [sub_zero]
      exact hg _ ht hu (by omega)
  obtain ⟨g,hg⟩ := step (X.sup P.r + 1)
  exact ⟨g,fun t ht hu => hg _ ht hu (Nat.lt_succ_of_le (Finset.le_sup ht))⟩

theorem detected (f : Cochain m A) (hu : ∀ t ∈ X, P.Upper t → f t = 0)
    (hc : ∀ t ∈ X, P.pick t = none → f t = 0)
    (hδ : ∀ t ∈ X, P.Upper t → δ f t = 0) :
    ∀ s ∈ X, f s = 0 := by
  intro s hs
  induction s using WellFounded.induction (measure P.r).wf with
  | h s ih =>
    cases hp : P.pick s with
    | none => exact hc _ hs hp
    | some v =>
      by_cases hv : v ∈ s
      · exact hu _ hs ⟨v,hv,hp⟩
      obtain ⟨ht,hr,htp⟩ := P.up _ hs _ hp
      have h := hδ _ ht ⟨v,Finset.mem_insert_self ..,htp⟩
      unfold δ at h
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_insert_self ..),Finset.erase_insert hv] at h
      · have he := congrArg (fun a : A => sgn (insert v s) v • a) h
        simpa [← mul_smul,sgn_sq] using he
      intro w hw hn
      have hsub := Finset.erase_subset w (insert v s)
      have hx := P.closed ht hsub
      rw [show f ((insert v s).erase w) = 0 from ?_,smul_zero]
      rcases P.face _ _ ht hsub with hl|⟨_,he⟩
      · rw [hr] at hl
        exact ih _ hl hx
      exact hu _ hx ⟨v,Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_insert_self ..⟩,he.trans htp⟩

theorem reduce
    (step : ∀ f : Cochain m Chr, (∀ s ∈ X, P.Upper s → f s = 0) →
      (∀ s ∈ X, δ f s = 0) → ∃ g : Cochain m Chr, ∀ s ∈ X, f s = δ g s) :
    ExactC X := by
  apply integral
  intro f hf
  obtain ⟨g,hg⟩ := P.normalize f
  obtain ⟨h,hh⟩ := step _ hg (by
    intro s hs
    rw [δ_sub,δδ,sub_zero,hf _ hs])
  refine ⟨h+g,fun s hs => ?_⟩
  rw [δ_add,Pi.add_apply,← hh _ hs,Pi.sub_apply,sub_add_cancel]

end Matching
end OMA.Aux_S_mo_364725.Co

/-! ## 8. Ordered faces and charts

Package the three sizes as a table with one inactive symbol. An occurrence
of x in y is a subset of the ordered slots of y selecting x. The two-deletion
identity makes selection independent of the order of deletions.

A flag stores occurrences of one smallest cell in finitely many targets,
including itself and at least one private target. Refinement restricts these
occurrences along a common slot injection. The original vertex set forms one
additional chart. For a fixed cell c, adjoining its occurrence to a flag
gives an ascending closure. Among the fixed occurrences there is a canonical
bottom, in the original chart for old cells and a singleton flag otherwise.
-/
namespace OMA.Aux_S_mo_364725.Horn
variable {I C : Type} {d n : ℕ} {B : Base n}
open Classical
noncomputable section
structure Table (C : Type) [Zero C] (I : Type) where
  ok : C → Prop
  size : C → ℕ
  face : C → ℕ → C
  arm : C → Option I
  zero : ok 0
  size0 : size 0 = 0
  f0 : ∀ j, face 0 j = 0
  arm0 : arm 0 = none
  pos : ∀ c, ok c → c ≠ 0 → 0 < size c
  finite : (Set.ofPred ok).Finite
  good : ∀ c, ok c → ∀ j, j < size c → ok (face c j)
  step : ∀ c, ok c → ∀ j, j < size c → face c j ≠ 0 → size (face c j) + 1 = size c
  fit : ∀ c, ok c → ∀ i j, i < j → j < size c → face (face c i) (j-1) = face (face c j) i
  part : ∀ c, ok c → ∀ j, j < size c → ∀ i, arm (face c j) = some i → arm c = some i
  exact : ∀ f : C → Chr, f 0 = 0 → (∀ c, ok c → alt (size c) f (face c) = 0) →
    ∃ g : C → Chr, g 0 = 0 ∧ ∀ c, ok c → f c = alt (size c) g (face c)

inductive Cell (I : Type) (d n : ℕ) where
  | nil
  | low (x : Low I d n)
  | mid (f : Middle I d n)
  | high (z : High I d n)

namespace Cell
instance : Zero (Cell I d n) := ⟨nil⟩

def E (x : Low I d n) : Cell I d n := if x=e0 then 0 else .low x
def M (x : Middle I d n) : Cell I d n := if x=f0 then 0 else .mid x
@[simp] theorem E0 : E (e0 : Low I d n) = 0 := if_pos rfl
@[simp] theorem M0 : M (f0 : Middle I d n) = 0 := if_pos rfl

def size : Cell I d n → ℕ
  | nil => 0
  | low _ => d
  | mid _ => d+1
  | high _ => d+2
def arm : Cell I d n → Option I
  | nil => none
  | low e => e.1
  | mid f => f.1
  | high t => some t.1

variable (H : Family I d B)
def ok : Cell I d n → Prop
  | nil => True
  | low e => H.lo e ∧ e ≠ e0
  | mid f => H.mi f ∧ f ≠ f0
  | high t => H.hi t
def face : Cell I d n → ℕ → Cell I d n
  | nil | low _ => 0
  | mid f => fun j => E (H.p f j)
  | high t => fun j => M (H.q t j)

theorem face_M (f : Middle I d n) (j : ℕ) : face H (M f) j = E (H.p f j) := by
  unfold M
  split
  · next h => rw [h,H.p0,E0]; rfl
  rfl

theorem good (c : Cell I d n) (hc : ok H c) (j : ℕ) (hj : j < size c) :
    ok H (face H c j) := by
  cases c with
  | nil | low => trivial
  | mid f =>
    simp only [face,E]
    split
    · trivial
    · next h => exact ⟨H.plow _ hc.1 _ (Nat.le_of_lt_succ hj),h⟩
  | high t =>
    simp only [face,M]
    split
    · trivial
    · next h => exact ⟨H.qmid _ hc _ (Nat.le_of_lt_succ hj),h⟩

theorem fit (c : Cell I d n) (hc : ok H c) (i j : ℕ) (hij : i < j) (hj : j < size c) :
    face H (face H c i) (j-1) = face H (face H c j) i := by
  cases c with
  | nil | low => rfl
  | mid f => simp only [face,E]; split_ifs <;> rfl
  | high t =>
    change face H (M (H.q t i)) (j-1) = face H (M (H.q t j)) i
    rw [face_M,face_M]
    exact congrArg E (H.fit t hc _ _ hij (Nat.le_of_lt_succ hj))

theorem part (c : Cell I d n) (hc : ok H c) (j : ℕ) (hj : j < size c)
    (i : I) (hi : arm (face H c j) = some i) : arm c = some i := by
  cases c with
  | nil | low => contradiction
  | mid f =>
    simp only [face,E] at hi
    split at hi
    · contradiction
    change (H.p f j).1 = some i at hi
    change f.1 = some i
    rcases f with ⟨o,x⟩
    cases o with
    | none =>
      cases x <;> simp [Family.p,eName,e0] at hi
    | some k =>
      simp only [Family.p,eName] at hi
      split at hi <;> first | contradiction | exact hi
  | high t =>
    simp only [face,M] at hi
    split at hi
    · contradiction
    change (H.q t j).1 = some i at hi
    simp only [Family.q,fName] at hi
    split at hi <;> first | contradiction | exact hi

def pack {A : Type} [Zero A] (e : Low I d n → A) (f : Middle I d n → A) :
    Cell I d n → A
  | .low x => e x
  | .mid x => f x
  | _ => 0

theorem pack_E {A : Type} [Zero A] (e : Low I d n → A) (f : Middle I d n → A)
    (he : e e0 = 0) (x : Low I d n) : pack e f (E x) = e x := by
  unfold E
  split
  · next h => rw [h,he]; rfl
  rfl

theorem pack_M {A : Type} [Zero A] (e : Low I d n → A) (f : Middle I d n → A)
    (hf : f f0 = 0) (x : Middle I d n) : pack e f (M x) = f x := by
  unfold M
  split
  · next h => rw [h,hf]; rfl
  rfl

theorem exactness (f : Cell I d n → Chr) (hf : f 0 = 0)
    (hc : ∀ c, ok H c → alt (size c) f (face H c) = 0) :
    ∃ g : Cell I d n → Chr, g 0 = 0 ∧ ∀ c, ok H c → f c = alt (size c) g (face H c) := by
  have h0 : f (E e0) = 0 := by rw [E0,hf]
  have h1 : f (M f0) = 0 := by rw [M0,hf]
  have hl := H.low_exact (fun x => f (E x)) h0 (by
    intro t ht
    by_cases hz : t=f0
    · subst t; simp [Family.δE,alt,H.p0,hf]
    exact hc (.mid t) ⟨ht,hz⟩)
  obtain ⟨e,he,heq⟩ := H.middle_exact (fun y => f (M y)) h1
    (fun t ht => hc (.high t) ht)
  obtain ⟨y,hy,hyq⟩ := H.top_surj (fun z => f (.high z))
  refine ⟨pack e y,rfl,?_⟩
  intro c h
  cases c with
  | nil => simp only [size,alt,Finset.range_zero,Finset.sum_empty]; exact hf
  | low x =>
    have hh := hl x h.1
    rw [E,if_neg h.2] at hh
    rw [hh]
    simp [face,alt,show pack e y (0 : Cell I d n) = 0 from rfl]
  | mid t =>
    have hh := heq t h.1
    rw [M,if_neg h.2] at hh
    simp only [face,alt,size,pack_E e y he]
    exact hh.symm
  | high t =>
    simp only [face,alt,size,pack_M e y hy]
    exact (hyq _ h).symm

def table [Fintype I] (hd : 3 ≤ d) : Table (Cell I d n) I where
  ok := ok H
  size := size
  face := face H
  arm := arm
  zero := trivial
  size0 := rfl
  f0 _ := rfl
  arm0 := rfl
  pos c _ h := by cases c <;> first | contradiction | (simp only [size]; omega)
  finite := by
    apply ((Set.finite_singleton (0 : Cell I d n)).union
      ((H.finite_lo.image low).union ((H.finite_mi.image mid).union (H.finite_hi.image high)))).subset
    rintro (_|x|y|z) h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_,h.1,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_,h.1,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_,h,rfl⟩))
  good := good H
  step c _ j _ h := by
    cases c with
    | nil | low => exact (h rfl).elim
    | mid | high =>
      simp only [face,E,M] at h ⊢
      split_ifs at h ⊢ <;> first | rfl | contradiction
  fit := fit H
  part := part H
  exact := exactness H
end Cell
end
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Slot
open Classical
noncomputable section
variable {α β : Type} [LinearOrder α] [LinearOrder β]

def rk (s : Finset α) (x : α) : ℕ := (s.filter (· < x)).card
variable {s t u : Finset α} {x y : α}

theorem bound (hx : x ∈ s) : rk s x < s.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset ..,fun h => ?_⟩
  exact (lt_irrefl x) (Finset.mem_filter.mp (h hx)).2

theorem strict (s : Finset α) : StrictMonoOn (rk s) (s : Set α) := by
  intro x hx y hy hxy
  apply Finset.card_lt_card
  refine ⟨?_,fun h => ?_⟩
  · intro z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,hz'.trans hxy⟩
  exact lt_irrefl x (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx,hxy⟩))).2

theorem ranks (s : Finset α) : s.image (rk s) = Finset.range s.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (bound hx)
  rw [Finset.card_image_of_injOn (strict s).injOn,Finset.card_range]

theorem erased_lt (hx : x ∈ s) (h : x < y) :
    rk (s.erase x) y = rk s y - 1 := by
  unfold rk
  rw [Finset.filter_erase,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx,h⟩)]

theorem erased_ge (s : Finset α) (h : y ≤ x) : rk (s.erase x) y = rk s y := by
  unfold rk
  rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp [not_lt.mpr h])]

theorem range_rk {k i : ℕ} (h : i < k) : rk (Finset.range k) i = i := by
  have he : (Finset.range k).filter (· < i) = Finset.range i := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [rk,he,Finset.card_range]

theorem image_rk {f : α → β} (hf : StrictMonoOn f s) (hx : x ∈ s) :
    rk (s.image f) (f x) = rk s x := by
  have he : (s.image f).filter (· < f x) = (s.filter (· < x)).image f := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,h⟩
      exact ⟨u,⟨hu,(hf.lt_iff_lt hu hx).mp h⟩,rfl⟩
    rintro ⟨u,⟨hu,h⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,hf hu hx h⟩
  rw [rk,he,Finset.card_image_of_injOn (hf.injOn.mono (Finset.filter_subset ..))]
  rfl

theorem image_erase {f : α → β} (hf : Set.InjOn f ↑s) (hx : x ∈ s) :
    (s.erase x).image f = (s.image f).erase (f x) := by
  ext y
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨u,⟨hn,hu⟩,rfl⟩
    exact ⟨fun h => hn (hf hu hx h),u,hu,rfl⟩
  rintro ⟨hn,u,hu,rfl⟩
  exact ⟨u,⟨fun h => hn (congrArg f h),hu⟩,rfl⟩

theorem pre (s : Finset α) (i : ℕ) (h : i < s.card) : ∃ v ∈ s, rk s v = i :=
  Finset.mem_image.mp <| by rw [ranks]; exact Finset.mem_range.mpr h

variable [Inhabited α]
def atSlot (s : Finset α) (i : ℕ) : α :=
  if hi : i < s.card then Classical.choose (pre s i hi) else default
theorem at_mem {i : ℕ} (h : i < s.card) : atSlot s i ∈ s := by
  rw [atSlot,dif_pos h]
  exact (Classical.choose_spec (pre s i h)).1
theorem rk_at {i : ℕ} (h : i < s.card) : rk s (atSlot s i) = i := by
  rw [atSlot,dif_pos h]
  exact (Classical.choose_spec (pre s i h)).2
theorem at_rk (hx : x ∈ s) : atSlot s (rk s x) = x :=
  (strict s).injOn (at_mem (bound hx)) hx (rk_at (bound hx))
theorem at_strict (s : Finset α) : StrictMonoOn (atSlot s) ↑(Finset.range s.card) := by
  intro i hi j hj h
  have h1 := Finset.mem_range.mp hi
  have h2 := Finset.mem_range.mp hj
  apply ((strict s).lt_iff_lt (at_mem h1) (at_mem h2)).mp
  rwa [rk_at h1,rk_at h2]
theorem image_all (s : Finset α) : (Finset.range s.card).image (atSlot s) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact at_mem (Finset.mem_range.mp hi)
  intro hx
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (bound hx),at_rk hx⟩

omit [Inhabited α] in
theorem sum_rank {A : Type} [AddCommMonoid A] (s : Finset α) (g : ℕ → A) :
    ∑ x ∈ s, g (rk s x) = ∑ j ∈ Finset.range s.card, g j := by
  rw [← ranks s,Finset.sum_image (strict s).injOn]

end
end OMA.Aux_S_mo_364725.Slot

namespace OMA.Aux_S_mo_364725.Horn.Table
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] (T : Table C I)
abbrev S := Finset ℕ
def chooseFace (s : S) (c : C) (t : S) : C :=
  if h : ∃ v ∈ s, v ∉ t then
    let v := Classical.choose h
    chooseFace (s.erase v) (T.face c (rk s v)) t
  else c
termination_by s.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

structure Real (s : S) (c : C) : Prop where
  ok : T.ok c
  size : c ≠ 0 → T.size c = s.card

variable {T} {s t u : S} {c : C} {v w : ℕ}

theorem Real.down (h : T.Real s c) (hv : v ∈ s) :
    T.Real (s.erase v) (T.face c (rk s v)) := by
  by_cases hc : c=0
  · subst c
    rw [T.f0]
    exact ⟨T.zero,fun h => (h rfl).elim⟩
  have hr := bound hv
  have hs := h.size hc
  refine ⟨T.good c h.ok _ (by omega),fun hn => ?_⟩
  have hh := T.step c h.ok (rk s v) (by omega) hn
  rw [Finset.card_erase_of_mem hv]
  omega

theorem Real.pair (h : T.Real s c) (hv : v ∈ s) (hw : w ∈ s) (hne : v ≠ w) :
    T.face (T.face c (rk s v)) (rk (s.erase v) w) =
      T.face (T.face c (rk s w)) (rk (s.erase w) v) := by
  by_cases hc : c=0
  · simp [hc,T.f0]
  have hr : ∀ x ∈ s, rk s x < T.size c := fun x hx => (h.size hc).symm ▸ bound hx
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [erased_lt hv hlt,erased_ge _ hlt.le]
    exact T.fit _ h.ok _ _ (strict s hv hw hlt) (hr _ hw)
  rw [erased_ge _ hlt.le,erased_lt hw hlt]
  exact (T.fit _ h.ok _ _ (strict s hw hv hlt) (hr _ hv)).symm

theorem Real.erase (h : T.Real s c) (hv : v ∈ s) (hn : v ∉ t) :
    T.chooseFace s c t = T.chooseFace (s.erase v) (T.face c (rk s v)) t := by
  induction s using Finset.strongInductionOn generalizing c v with
  | _ s ih =>
    have hex : ∃ w ∈ s, w ∉ t := ⟨v,hv,hn⟩
    rw [chooseFace,dif_pos hex]
    let w := Classical.choose hex
    have hw : w ∈ s := (Classical.choose_spec hex).1
    have hnt : w ∉ t := (Classical.choose_spec hex).2
    change T.chooseFace (s.erase w) (T.face c (rk s w)) t = _
    by_cases he : v=w
    · rw [he]
    rw [ih _ (Finset.erase_ssubset hw) (h.down hw) (Finset.mem_erase.mpr ⟨he,hv⟩) hn,
      ih _ (Finset.erase_ssubset hv) (h.down hv) (Finset.mem_erase.mpr ⟨Ne.symm he,hw⟩) hnt,
      h.pair hv hw he,Finset.erase_right_comm]

theorem self (T : Table C I) (s : S) (c : C) : T.chooseFace s c s = c := by
  rw [chooseFace,dif_neg (by simp)]

theorem exist_drop (h : t ⊆ s) (hne : t ≠ s) : ∃ v ∈ s, v ∉ t := by
  by_contra! hh
  exact hne (Finset.Subset.antisymm h hh)

theorem Real.sub (h : T.Real s c) (ht : t ⊆ s) :
    T.Real t (T.chooseFace s c t) ∧ (c=0 → T.chooseFace s c t = 0) ∧
    (∀ i, T.arm (T.chooseFace s c t) = some i → T.arm c = some i) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases he : t=s
    · subst t; rw [T.self]; exact ⟨h,id,fun _ => id⟩
    obtain ⟨v,hv,hn⟩ := exist_drop ht he
    rw [h.erase hv hn]
    obtain ⟨h1,h2,h3⟩ := ih _ (Finset.erase_ssubset hv) (h.down hv)
      (Finset.subset_erase.mpr ⟨ht,hn⟩)
    refine ⟨h1,fun hc => h2 (by rw [hc,T.f0]),fun i hi => ?_⟩
    by_cases hc : c=0
    · have hh := h3 i hi
      simp [hc,T.f0,T.arm0] at hh
    exact T.part _ h.ok _ (by rw [h.size hc]; exact bound hv) _ (h3 i hi)

theorem Real.comp (h : T.Real s c) (ht : t ⊆ s) (hu : u ⊆ t) :
    T.chooseFace s c u = T.chooseFace t (T.chooseFace s c t) u := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases he : t=s
    · subst t; rw [T.self]
    obtain ⟨v,hv,hn⟩ := exist_drop ht he
    rw [h.erase hv (show v ∉ u from fun hx => hn (hu hx)),h.erase hv hn]
    exact ih _ (Finset.erase_ssubset hv) (h.down hv) (Finset.subset_erase.mpr ⟨ht,hn⟩)

theorem Real.map (h : T.Real s c) (ht : t ⊆ s) {f : ℕ → ℕ} (hf : StrictMonoOn f s) :
    T.chooseFace (s.image f) c (t.image f) = T.chooseFace s c t := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases he : t=s
    · subst t; rw [T.self,T.self]
    obtain ⟨v,hv,hn⟩ := exist_drop ht he
    have him : T.Real (s.image f) c :=
      ⟨h.ok,fun hc => by rw [Finset.card_image_of_injOn hf.injOn,h.size hc]⟩
    have hnt : f v ∉ t.image f := by
      intro h'
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h'
      exact hn (hf.injOn (ht hw) hv he ▸ hw)
    rw [him.erase (Finset.mem_image_of_mem f hv) hnt,← image_erase hf.injOn hv,image_rk hf hv,
      h.erase hv hn]
    exact ih _ (Finset.erase_ssubset hv) (h.down hv) (Finset.subset_erase.mpr ⟨ht,hn⟩)
      (hf.mono (Finset.erase_subset ..))

end
end OMA.Aux_S_mo_364725.Horn.Table

namespace OMA.Aux_S_mo_364725.Horn.Table
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] (T : Table C I)

def slots (c : C) := Finset.range (T.size c)
def push (a s : S) : S := s.image (atSlot a)
variable {a b s t u : S}

theorem push_sub (h : s ⊆ Finset.range a.card) : push a s ⊆ a := by
  rw [push]
  exact (Finset.image_mono (atSlot a) h).trans (image_all a).subset

theorem push_card (h : s ⊆ Finset.range a.card) : (push a s).card = s.card :=
  Finset.card_image_of_injOn ((at_strict a).injOn.mono h)

theorem push_mono (a : S) (h : s ⊆ t) : push a s ⊆ push a t := Finset.image_mono (atSlot a) h

theorem push_full (a : S) : push a (Finset.range a.card) = a := image_all a

theorem push_id {k : ℕ} (h : s ⊆ Finset.range k) : push (Finset.range k) s = s := by
  have he (v : ℕ) (hv : v ∈ s) : atSlot (Finset.range k) v = v := by
    simpa only [range_rk (Finset.mem_range.mp (h hv))] using at_rk (h hv)
  exact (Finset.image_congr he).trans Finset.image_id

theorem push_at (h : b ⊆ Finset.range a.card) {i : ℕ} (hi : i < b.card) :
    atSlot (push a b) i = atSlot a (atSlot b i) := by
  have hx := at_mem hi
  have hm : atSlot a (atSlot b i) ∈ push a b := Finset.mem_image_of_mem _ hx
  have hr : rk (push a b) (atSlot a (atSlot b i)) = i :=
    (image_rk ((at_strict a).mono h) hx).trans (rk_at hi)
  exact (congrArg (atSlot (push a b)) hr.symm).trans (at_rk hm)

theorem push_assoc (h : b ⊆ Finset.range a.card) (hs : s ⊆ Finset.range b.card) :
    push (push a b) s = push a (push b s) := by
  change _ = Finset.image _ (Finset.image _ s)
  rw [Finset.image_image]
  exact Finset.image_congr fun i hi => push_at h (Finset.mem_range.mp (hs hi))

theorem push_strict {k : ℕ} (a : S) (ha : a.card = k) :
    StrictMonoOn (atSlot a) ↑(Finset.range k) := by rw [← ha]; exact at_strict _

structure Arrow (x y : C) (s : S) : Prop where
  ox : T.ok x
  nx : x ≠ 0
  oy : T.ok y
  ny : y ≠ 0
  sub : s ⊆ T.slots y
  val : T.chooseFace (T.slots y) y s = x

variable {T} {x y z : C}
theorem real_slots (h : T.ok x) : T.Real (T.slots x) x := ⟨h,fun _ => by simp [slots]⟩
theorem ident (h : T.ok x) (hn : x ≠ 0) : T.Arrow x x (T.slots x) :=
  ⟨h,hn,h,hn,Finset.Subset.refl _,T.self ..⟩

namespace Arrow
theorem card (f : T.Arrow x y s) : s.card = T.size x :=
  ((real_slots f.oy).sub f.sub).1.size (by rw [f.val]; exact f.nx) |>.symm.trans
    (congrArg T.size f.val)

theorem size_le (f : T.Arrow x y s) : T.size x ≤ T.size y := by
  have h := Finset.card_le_card f.sub
  simpa [slots,f.card] using h

theorem rigid (f : T.Arrow x y s) (h : T.size y ≤ T.size x) :
    x = y ∧ s = T.slots y := by
  have he : s = T.slots y := Finset.eq_of_subset_of_card_le f.sub (by
    simp [slots,f.card,h])
  exact ⟨f.val.symm.trans (by rw [he,T.self]),he⟩

theorem part (f : T.Arrow x y s) {i : I} (h : T.arm x = some i) : T.arm y = some i :=
  ((real_slots f.oy).sub f.sub).2.2 i (by rw [f.val]; exact h)

theorem comp (f : T.Arrow x y s) (g : T.Arrow y z t) : T.Arrow x z (push t s) := by
  have h : s ⊆ Finset.range t.card := by rw [g.card]; exact f.sub
  refine ⟨f.ox,f.nx,g.oy,g.ny,(push_sub h).trans g.sub,?_⟩
  rw [(real_slots g.oy).comp g.sub (push_sub h),g.val]
  have he := (real_slots f.oy).map f.sub (f:=atSlot t) (push_strict _ g.card)
  have hall : (T.slots y).image (atSlot t) = t := by
    unfold slots
    rw [← g.card,image_all]
  rw [hall,f.val] at he
  exact he

theorem select (g : T.Arrow y z t) (h : s ⊆ T.slots y) :
    T.chooseFace (T.slots z) z (push t s) = T.chooseFace (T.slots y) y s := by
  have hs : s ⊆ Finset.range t.card := by rw [g.card]; exact h
  rw [(real_slots g.oy).comp g.sub (push_sub hs),g.val]
  have he := (real_slots g.ox).map h (f:=atSlot t) (push_strict _ g.card)
  have hall : (T.slots y).image (atSlot t) = t := by
    unfold slots
    rw [← g.card,image_all]
  rw [hall] at he
  exact he

end Arrow
end
end OMA.Aux_S_mo_364725.Horn.Table

namespace OMA.Aux_S_mo_364725.Horn.Table
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] (T : Table C I)

structure Flag where
  c : C
  color : I
  r : Finset (C × S)
  id : (c,T.slots c) ∈ r
  arr : ∀ y t, (y,t) ∈ r → T.Arrow c y t
  thin : ∀ y s t, (y,s) ∈ r → (y,t) ∈ r → s=t
  hit : ∃ y t, (y,t) ∈ r ∧ T.arm y = some color
  single : ∀ y s, (y,s) ∈ r → ∀ i, T.arm y = some i → color = i

namespace Flag
variable {T}
variable {F G H : T.Flag} {s t u : S} {x y : C}

theorem arr_id (F : T.Flag) : T.Arrow F.c F.c (T.slots F.c) := F.arr _ _ F.id

def keys (F : T.Flag) := F.r.image Prod.fst

theorem key_iff : y ∈ F.keys ↔ ∃ s, (y,s) ∈ F.r := by simp [keys]

structure Ext (F G : T.Flag) (s : S) : Prop where
  arr : T.Arrow G.c F.c s
  sub : ∀ y t, (y,t) ∈ F.r → (y,push t s) ∈ G.r

theorem Ext.mem (h : F.Ext G s) : (F.c,s) ∈ G.r := by
  simpa only [slots,push_id h.arr.sub] using h.sub _ _ F.id

theorem Ext.unique (h : F.Ext G s) (h' : F.Ext G t) : s=t := G.thin _ _ _ h.mem h'.mem

theorem Ext.color (h : F.Ext G s) : F.color = G.color := by
  obtain ⟨y,t,ht,ha⟩ := F.hit
  exact (G.single _ _ (h.sub _ _ ht) _ ha).symm

theorem Ext.keys (h : F.Ext G s) : F.keys ⊆ G.keys := by
  intro y hy
  obtain ⟨t,ht⟩ := key_iff.mp hy
  exact key_iff.mpr ⟨_,h.sub _ _ ht⟩

theorem Ext.refl (F : T.Flag) : F.Ext F (T.slots F.c) := by
  refine ⟨F.arr_id,fun y t ht => ?_⟩
  rw [slots,← (F.arr _ _ ht).card,push_full]
  exact ht

theorem Ext.comp (h : F.Ext G s) (g : G.Ext H t) : F.Ext H (push s t) := by
  refine ⟨g.arr.comp h.arr,fun y u hu => ?_⟩
  have h1 : s ⊆ Finset.range u.card := by rw [(F.arr _ _ hu).card]; exact h.arr.sub
  have h2 : t ⊆ Finset.range s.card := by rw [h.arr.card]; exact g.arr.sub
  rw [← push_assoc h1 h2]
  exact g.sub _ _ (h.sub _ _ hu)

theorem eq_of (hc : F.c = G.c) (hi : F.color = G.color) (hr : F.r = G.r) : F = G := by
  cases F; cases G; congr

theorem Ext.rigid (h : F.Ext G s) (hn : G.keys.card ≤ F.keys.card) :
    F = G ∧ s = T.slots F.c := by
  have hk := Finset.eq_of_subset_of_card_le h.keys hn
  have hc : G.c ∈ F.keys := hk.symm ▸ key_iff.mpr ⟨_,G.id⟩
  obtain ⟨t,ht⟩ := key_iff.mp hc
  obtain ⟨he,hs⟩ := h.arr.rigid (F.arr _ _ ht).size_le
  refine ⟨eq_of he.symm h.color ?_,hs⟩
  have sub : F.r ⊆ G.r := by
    rintro ⟨y,u⟩ hu
    have h' := h.sub _ _ hu
    rw [hs,slots,← (F.arr _ _ hu).card,push_full] at h'
    exact h'
  apply Finset.Subset.antisymm sub
  rintro ⟨y,u⟩ hu
  have hy : y ∈ F.keys := by rw [hk]; exact key_iff.mpr ⟨_,hu⟩
  obtain ⟨v,hv⟩ := key_iff.mp hy
  rw [G.thin _ _ _ hu (sub hv)]
  exact hv

def singleFlag {i : I} (hx : T.ok x) (hn : x ≠ 0) (ha : T.arm x = some i) : T.Flag where
  c := x
  color := i
  r := {(x,T.slots x)}
  id := Finset.mem_singleton_self _
  arr := by
    intro y t ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp ht)
    exact ident hx hn
  thin := by simp; grind
  hit := ⟨_,_,Finset.mem_singleton_self _,ha⟩
  single := by simp; grind

theorem single_ext {i : I} (hx : T.ok x) (hn : x ≠ 0) (ha : T.arm x = some i)
    (h : (x,s) ∈ F.r) : (singleFlag hx hn ha).Ext F s := by
  refine ⟨F.arr _ _ h,?_⟩
  intro y t ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp ht)
  rw [slots,push_id (F.arr _ _ h).sub]
  exact h

def adjoin (F : T.Flag) (h : T.Arrow x F.c s) : T.Flag where
  c := x
  color := F.color
  r := insert (x,T.slots x) (F.r.image fun p => (p.1,push p.2 s))
  id := Finset.mem_insert_self ..
  arr := by
    intro y t ht
    simp only [Finset.mem_insert,Finset.mem_image,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,rfl⟩|⟨⟨z,u⟩,hu,rfl,rfl⟩
    · exact ident h.ox h.nx
    · exact h.comp (F.arr _ _ hu)
  thin := by
    intro y t u ht hu
    simp only [Finset.mem_insert,Finset.mem_image,Prod.mk.injEq] at ht hu
    have key (v : S) (hv : (x,v) ∈ F.r) : push v s = T.slots x :=
      ((h.comp (F.arr _ _ hv)).rigid le_rfl).2
    rcases ht with ⟨rfl,rfl⟩|⟨⟨z,v⟩,hv,rfl,rfl⟩
    · rcases hu with ⟨_,rfl⟩|⟨⟨z,w⟩,hw,rfl,rfl⟩
      · rfl
      · exact (key _ hw).symm
    · rcases hu with ⟨rfl,rfl⟩|⟨⟨z,w⟩,hw,rfl,rfl⟩
      · exact key _ hv
      · rw [F.thin _ _ _ hv hw]
  hit := by
    obtain ⟨y,t,ht,ha⟩ := F.hit
    exact ⟨y,push t s,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,ht,rfl⟩),ha⟩
  single := by
    intro y t ht i hi
    simp only [Finset.mem_insert,Finset.mem_image,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,_⟩|⟨⟨z,v⟩,hv,rfl,_⟩
    · exact F.single _ _ F.id i (h.part hi)
    · exact F.single _ _ hv i hi

theorem ext_adjoin (h : T.Arrow x F.c s) : F.Ext (F.adjoin h) s :=
  ⟨h,fun y t ht => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(y,t),ht,rfl⟩)⟩

theorem adjoin_ext (h : F.Ext G s) : (F.adjoin h.arr).Ext G (T.slots G.c) := by
  refine ⟨G.arr_id,?_⟩
  intro y t ht
  have he : t.card = T.size G.c := ((F.adjoin h.arr).arr _ _ ht).card
  rw [slots,← he,push_full]
  simp only [adjoin,Finset.mem_insert,Finset.mem_image,Prod.mk.injEq] at ht
  rcases ht with ⟨rfl,rfl⟩|⟨⟨z,u⟩,hu,rfl,rfl⟩
  · exact G.id
  · exact h.sub _ _ hu

instance finite [Finite I] : Finite T.Flag := by
  let W := T.finite.toFinset
  let m := W.sup T.size
  let R := W ×ˢ (Finset.range m).powerset
  have hk (F : T.Flag) : F.c ∈ W := T.finite.mem_toFinset.mpr F.arr_id.ox
  have hs (F : T.Flag) : F.r ∈ R.powerset := by
    apply Finset.mem_powerset.mpr
    rintro ⟨y,t⟩ ht
    have h := F.arr _ _ ht
    have hy : y ∈ W := T.finite.mem_toFinset.mpr h.oy
    exact Finset.mem_product.mpr ⟨hy,Finset.mem_powerset.mpr
      (h.sub.trans (Finset.range_mono (Finset.le_sup hy)))⟩
  let emb : T.Flag → ↥W × I × ↥R.powerset := fun F => (⟨_,hk F⟩,F.color,⟨_,hs F⟩)
  apply Finite.of_injective emb
  intro F G h
  simp only [emb,Prod.mk.injEq,Subtype.mk.injEq] at h
  exact eq_of h.1 h.2.1 h.2.2

end Flag
end
end OMA.Aux_S_mo_364725.Horn.Table

namespace OMA.Aux_S_mo_364725.Horn.Table
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] (T : Table C I)

structure Root (m : ℕ) where
  allowed : S → Prop
  label : S → C
  sub : ∀ s, allowed s → s ⊆ Finset.range m
  down : ∀ s, allowed s → ∀ t, t ⊆ s → allowed t
  real : ∀ s, allowed s → T.Real s (label s)
  del : ∀ s, allowed s → ∀ v ∈ s, label (s.erase v) = T.face (label s) (rk s v)
  old : ∀ s, allowed s → T.arm (label s) = none
  unique : ∀ s t, allowed s → allowed t → label s ≠ 0 → label s = label t → s=t
  covers : ∀ c, T.ok c → c ≠ 0 → T.arm c = none → ∃ s, allowed s ∧ label s = c

abbrev J := Option T.Flag
def height : T.J → ℕ
  | none => 0
  | some F => F.keys.card

namespace Root
variable {T} {m : ℕ} (R : T.Root m)
variable {i j k : T.J} {s t u : S} {c : C}

theorem lab_sub (hs : R.allowed s) (ht : t ⊆ s) :
    R.label t = T.chooseFace s (R.label s) t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : t=s
    · subst t; rw [T.self]
    obtain ⟨v,hv,hn⟩ := exist_drop ht he
    rw [(R.real _ hs).erase hv hn,← R.del _ hs _ hv]
    exact ih _ (Finset.erase_ssubset hv) (R.down s hs _ (Finset.erase_subset ..))
      (Finset.subset_erase.mpr ⟨ht,hn⟩)

def width (m : ℕ) : T.J → ℕ
  | none => m
  | some F => T.size F.c

def allow : T.J → S → Prop
  | none,s => R.allowed s
  | some F,s => s ⊆ T.slots F.c

def lab : T.J → S → C
  | none,s => R.label s
  | some F,s => T.chooseFace (T.slots F.c) F.c s

def Link : T.J → T.J → S → Prop
  | none,none,s => s = Finset.range m
  | none,some G,s => R.allowed s ∧ R.label s = G.c
  | some _,none,_ => False
  | some F,some G,s => F.Ext G s

theorem valid (h : R.allow i s) : T.Real s (R.lab i s) := by
  cases i with
  | none => exact R.real _ h
  | some F => exact ((real_slots F.arr_id.ox).sub h).1

theorem bounded (h : R.allow i s) : s ⊆ Finset.range (width m i) := by
  cases i with
  | none => exact R.sub _ h
  | some F => exact h

theorem mono (h : R.allow i s) (ht : t ⊆ s) : R.allow i t := by
  cases i with
  | none => exact R.down _ h _ ht
  | some F => exact ht.trans h

theorem restr (h : R.allow i s) (ht : t ⊆ s) :
    R.lab i t = T.chooseFace s (R.lab i s) t := by
  cases i with
  | none => exact R.lab_sub h ht
  | some F => exact (real_slots F.arr_id.ox).comp h ht

theorem restrictPush (h : R.allow i s) (ht : t ⊆ Finset.range s.card) :
    R.lab i (push s t) = T.chooseFace (Finset.range s.card) (R.lab i s) t := by
  rw [R.restr h (push_sub ht)]
  have hh := R.valid h
  have hv : T.Real (Finset.range s.card) (R.lab i s) :=
    ⟨hh.ok,fun hn => by rw [Finset.card_range,hh.size hn]⟩
  have he := hv.map ht (at_strict s)
  rw [image_all] at he
  exact he

theorem refl (i : T.J) : R.Link i i (Finset.range (width m i)) := by
  cases i with
  | none => rfl
  | some F => exact .refl F

variable {R}
namespace Link

theorem card (h : R.Link i j s) : s.card = width m j := by
  cases i <;> cases j
  · exact (congrArg Finset.card h).trans (Finset.card_range _)
  · next F =>
      have he := (R.real s h.1).size (by rw [h.2]; exact F.arr_id.nx)
      rw [h.2] at he
      exact he.symm
  · contradiction
  · exact h.arr.card

theorem sub (h : R.Link i j s) : s ⊆ Finset.range (width m i) := by
  cases i <;> cases j
  · exact Eq.subset h
  · exact R.sub s h.1
  · contradiction
  · exact h.arr.sub

theorem uniq (h : R.Link i j s) (g : R.Link i j t) : s=t := by
  cases i <;> cases j
  · exact Eq.trans h (Eq.symm g)
  · next F => exact R.unique _ _ h.1 g.1 (by rw [h.2]; exact F.arr_id.nx) (h.2.trans g.2.symm)
  · contradiction
  · exact Flag.Ext.unique h g

theorem rigid (h : R.Link i j s) (hn : T.height j ≤ T.height i) :
    i=j ∧ s=Finset.range (width m i) := by
  cases i <;> cases j
  · exact ⟨rfl,h⟩
  · next F =>
      have hp := Finset.card_pos.mpr (show F.keys.Nonempty from
        ⟨F.c,Flag.key_iff.mpr ⟨_,F.id⟩⟩)
      exact (Nat.not_le.mpr hp hn).elim
  · contradiction
  · obtain ⟨he,hs⟩ := Flag.Ext.rigid h hn
    exact ⟨congrArg some he,hs⟩

theorem carries (h : R.Link i j s) (ht : R.allow j t) :
    R.allow i (push s t) ∧ R.lab i (push s t) = R.lab j t := by
  have h1 : t ⊆ Finset.range s.card := by rw [h.card]; exact R.bounded ht
  cases i <;> cases j
  · have he : s = Finset.range m := h
    rw [he,push_id (k:=m) (R.bounded ht)]
    exact ⟨ht,rfl⟩
  · next G =>
      refine ⟨R.down _ h.1 _ (push_sub h1),?_⟩
      have he := R.restrictPush (i:=none) h.1 h1
      simp only [lab,h.2,h.card] at he
      exact he
  · contradiction
  · exact ⟨(push_sub h1).trans h.arr.sub,h.arr.select ht⟩

theorem comp (h : R.Link i j s) (g : R.Link j k t) : R.Link i k (push s t) := by
  cases j with
  | none =>
    cases i with
    | some => contradiction
    | none =>
      rw [show s=Finset.range m from h,push_id (k:=m) g.sub]
      exact g
  | some G =>
    cases k with
    | none => contradiction
    | some H =>
      cases i with
      | some F => exact Flag.Ext.comp h g
      | none =>
        have he := h.carries (t:=t) (show R.allow (some G) t from g.arr.sub)
        exact ⟨he.1,he.2.trans g.arr.val⟩

end Link
end Root
end
end OMA.Aux_S_mo_364725.Horn.Table

namespace OMA.Aux_S_mo_364725.Horn.Table.Root
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m : ℕ} (R : T.Root m)

structure Occ (c : C) where
  j : T.J
  s : S
  ok : R.allow j s
  he : R.lab j s = c

namespace Occ
variable {R} {c : C} {p q r : R.Occ c}

def Rel (p q : R.Occ c) : Prop := ∃ t, R.Link p.j q.j t ∧ p.s = push t q.s

theorem card (p : R.Occ c) (hc : c ≠ 0) : p.s.card = T.size c := by
  have h := R.valid p.ok
  rw [p.he] at h
  exact (h.size hc).symm

theorem bounded (p : R.Occ c) : p.s ⊆ Finset.range (width m p.j) := R.bounded p.ok

theorem eq (h1 : p.j=q.j) (h2 : p.s=q.s) : p=q := by cases p; cases q; congr

theorem Rel.refl (p : R.Occ c) : Rel p p :=
  ⟨_,R.refl p.j,(push_id p.bounded).symm⟩

theorem Rel.trans (h : Rel p q) (g : Rel q r) : Rel p r := by
  obtain ⟨a,ha,h1⟩ := h
  obtain ⟨b,hb,h2⟩ := g
  refine ⟨_,ha.comp hb,?_⟩
  rw [h1,h2,push_assoc (by rw [ha.card]; exact hb.sub) (by rw [hb.card]; exact r.bounded)]

theorem Rel.rigid (h : Rel p q) (hn : T.height q.j ≤ T.height p.j) : p=q := by
  obtain ⟨a,ha,h1⟩ := h
  obtain ⟨h2,h3⟩ := ha.rigid hn
  refine eq h2 ?_
  rw [h1,h3,h2,push_id q.bounded]

def fixed (p : R.Occ c) := p.j=none ∨ p.s = Finset.range (width m p.j)
def bottom (p : R.Occ c) := p.j=none ∨ p.fixed ∧ T.arm c ≠ none ∧ T.height p.j ≤ 1

theorem root_fixed (p : R.Occ c) (h : p.j = none) : p.bottom := Or.inl h

theorem rooted (p : R.Occ c) (h : p.j = none) : T.arm c = none := by
  have he := p.he
  have ho := p.ok
  rw [h] at he ho
  exact (congrArg T.arm he).symm.trans (R.old _ ho)

def whole (F : T.Flag) : R.Occ F.c :=
  ⟨some F,T.slots F.c,Finset.Subset.refl _,T.self ..⟩

theorem whole_fixed (F : T.Flag) : (whole (R:=R) F).fixed := Or.inr rfl

theorem of_flag (F : T.Flag) (s : S) (hs : R.allow (some F) s)
    (he : R.lab (some F) s = c) (hc : c ≠ 0) : T.Arrow c F.c s :=
  ⟨by rw [← he]; exact (R.valid hs).ok,hc,F.arr_id.ox,F.arr_id.nx,hs,he⟩

theorem close_exists (p : R.Occ c) (hc : c ≠ 0) :
    ∃ z : R.Occ c, z.fixed ∧ p.Rel z ∧ ∀ q, p.Rel q → q.fixed → z.Rel q := by
  by_cases h : p.fixed
  · exact ⟨p,h,.refl _,fun _ h' _ => h'⟩
  rcases p with ⟨_|F,s,hs,he⟩
  · exact (h (Or.inl rfl)).elim
  have ha := of_flag F s hs he hc
  let H := F.adjoin ha
  let z : R.Occ c := whole H
  refine ⟨z,Or.inr rfl,⟨s,Flag.ext_adjoin ha,?_⟩,?_⟩
  · change s = push s (Finset.range (T.size c))
    rw [← ha.card,push_full]
  rintro ⟨_|G,t,ht,ht'⟩ ⟨u,hu,heq⟩ hfix
  · contradiction
  have ht0 : t = T.slots G.c := hfix.resolve_left (by simp)
  subst t
  have hgc : G.c = c := (T.self _ _).symm.trans ht'
  have hu' : F.Ext G u := hu
  change s = push u (Finset.range (T.size G.c)) at heq
  rw [← hu'.arr.card,push_full] at heq
  subst u
  subst hgc
  exact ⟨_,show R.Link (some (F.adjoin ha)) (some G) (T.slots G.c) from
    Flag.adjoin_ext hu',(push_id (Finset.Subset.refl _)).symm⟩

theorem core_exists (R : T.Root m) (hc : T.ok c) (hn : c ≠ 0) :
    ∃ z : R.Occ c, z.bottom ∧ ∀ q, q.fixed → z.Rel q := by
  cases h : T.arm c with
  | none =>
    obtain ⟨s,hs,he⟩ := R.covers _ hc hn h
    refine ⟨⟨none,s,hs,he⟩,Or.inl rfl,?_⟩
    rintro ⟨_|F,t,ht,ht'⟩ hfix
    · have heq : s=t := R.unique _ _ hs ht (by rwa [he]) (he.trans ht'.symm)
      exact ⟨_,R.refl none,heq.trans (push_id (R.sub _ ht)).symm⟩
    have ht0 : t = T.slots F.c := hfix.resolve_left (by simp)
    subst t
    have hfc : F.c = c := (T.self _ _).symm.trans ht'
    refine ⟨s,show R.Link none (some F) s from ⟨hs,he.trans hfc.symm⟩,?_⟩
    change s = push s (Finset.range (T.size F.c))
    rw [hfc,← (R.real _ hs).size (by rwa [he]) |>.symm.trans (congrArg T.size he),push_full]
  | some i =>
    let F := Flag.singleFlag hc hn h
    refine ⟨whole F,Or.inr ⟨Or.inr rfl,by simp [h],?_⟩,?_⟩
    · change F.keys.card ≤ 1
      simp [F,Flag.singleFlag,Flag.keys]
    rintro ⟨_|G,t,ht,ht'⟩ hfix
    · have ho : T.arm c = none := (congrArg T.arm ht').symm.trans (R.old _ ht)
      exact (by rw [h] at ho; contradiction)
    have ht0 : t = T.slots G.c := hfix.resolve_left (by simp)
    subst t
    have hgc : G.c = c := (T.self _ _).symm.trans ht'
    subst hgc
    exact ⟨_,show R.Link (some F) (some G) (T.slots G.c) from
      Flag.single_ext hc hn h G.id,(push_id (Finset.Subset.refl _)).symm⟩

theorem bottom_fixed (h : p.bottom) : p.fixed := h.elim Or.inl And.left

theorem bottom_min (h : p.Rel q) (hq : q.bottom) : p=q := by
  apply h.rigid
  rcases hq with hq|⟨_,hn,hq⟩
  · rw [hq]; exact Nat.zero_le _
  apply hq.trans
  cases he : p.j with
  | none => exact (hn (p.rooted he)).elim
  | some F => exact Finset.card_pos.mpr ⟨F.c,Flag.key_iff.mpr ⟨_,F.id⟩⟩

end Occ
end
end OMA.Aux_S_mo_364725.Horn.Table.Root

namespace OMA.Aux_S_mo_364725.Horn.Table.Root
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} (R : T.Root m)

structure Place (M : ℕ) where
  code : T.J → ℕ → Fin M
  chart : Fin M → T.J
  slot : Fin M → ℕ
  apex : Fin M
  v : Fin M
  w : Fin M
  sig : w ≠ v
  av : apex ≠ v
  aw : apex ≠ w
  safe : ∀ i k, k < width m i → code i k ≠ apex ∧ code i k ≠ v ∧ code i k ≠ w
  ch : ∀ i k, k < width m i → chart (code i k) = i
  sl : ∀ i k, k < width m i → slot (code i k) = k
  mono : ∀ i, StrictMonoOn (code i) ↑(Finset.range (width m i))
  lt : ∀ i j s, R.Link i j s → i ≠ j →
    ∀ k l, k < width m i → l < width m j → code i k < code j l

theorem place_exists [Finite I] (d : ℕ) : ∃ M, d+3 ≤ M ∧ Nonempty (R.Place M) := by
  let _ := Fintype.ofFinite T.J
  let n := Fintype.card T.J
  let e := Fintype.equivFin T.J
  let f := fun i => T.height i * n + (e i).val
  have flt (i j : T.J) (h : T.height i < T.height j) : f i < f j := by
    have h1 : (e i).val < n := (e i).isLt
    have h2 := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at h2
    unfold f
    omega
  have finj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy (T.height i) (T.height j) with h1|h1|h1
    · exact (ne_of_lt (flt _ _ h1) h).elim
    · unfold f at h
      rw [h1] at h
      exact e.injective (Fin.ext (Nat.add_left_cancel h))
    · exact (ne_of_lt (flt _ _ h1) h.symm).elim
  let W := Finset.univ.sup (width (T:=T) m)
  let b := fun (p : T.J × ℕ) => f p.1 * W + p.2
  have ltW (i : T.J) (k : ℕ) (h : k < width m i) : k < W :=
    lt_of_lt_of_le h (Finset.le_sup (Finset.mem_univ _))
  have blt (i j : T.J) (h : f i < f j) (k l : ℕ) (hk : k < width m i) :
      b (i,k) < b (j,l) := by
    have h1 := ltW _ _ hk
    have h2 := Nat.mul_le_mul_right W h
    rw [Nat.succ_mul] at h2
    change f i * W + k < f j * W + l
    omega
  let L := Finset.univ.sup (fun i => f i * W + W) + d
  let N := L+3
  have hb (i : T.J) (k : ℕ) (h : k < width m i) : b (i,k) < L :=
    lt_of_lt_of_le (Nat.add_lt_add_left (ltW i k h) (f i * W))
      (le_trans (Finset.le_sup (f:=fun i => f i * W + W) (Finset.mem_univ i)) (Nat.le_add_right _ _))
  let code (i : T.J) (k : ℕ) : Fin N :=
    if h : k < width m i then ⟨b (i,k),lt_trans (hb i k h) (by unfold N; omega)⟩ else ⟨L,by unfold N; omega⟩
  have hc (i : T.J) (k : ℕ) (h : k < width m i) : (code i k).val = b (i,k) := by
    simp [code,h]
  let D := {p : T.J × ℕ // p.2 < width m p.1}
  let g (p : D) := code p.val.1 p.val.2
  have gin : Function.Injective g := by
    rintro ⟨⟨i,k⟩,hk⟩ ⟨⟨j,l⟩,hl⟩ h
    change code i k = code j l at h
    have he := congrArg Fin.val h
    rw [hc _ _ hk,hc _ _ hl] at he
    rcases lt_trichotomy (f i) (f j) with h1|h1|h1
    · exact (ne_of_lt (blt i j h1 k l hk) he).elim
    · have := finj h1
      subst j
      have : k=l := Nat.add_left_cancel (show f i*W + k = f i*W + l from he)
      subst l; rfl
    · exact (ne_of_lt (blt j i h1 l k hl) he.symm).elim
  let read := fun u => Function.extend g (fun p => p.val) (fun _ => (none,0)) u
  have hr (i : T.J) (k : ℕ) (h : k < width m i) : read (code i k) = (i,k) :=
    gin.extend_apply _ _ ⟨(i,k),h⟩
  refine ⟨N,by unfold N L; omega,⟨code,fun u => (read u).1,fun u => (read u).2,
    ⟨L,by unfold N; omega⟩,⟨L+1,by unfold N; omega⟩,⟨L+2,by unfold N; omega⟩,
    ?_,?_,?_,?_,fun i k h => congrArg Prod.fst (hr i k h),
    fun i k h => congrArg Prod.snd (hr i k h),?_,?_⟩⟩
  · simp
  · simp
  · simp
  · intro i k hk
    have he := hb i k hk
    simp only [Ne,Fin.ext_iff,hc _ _ hk]
    omega
  · intro i k hk l hl h
    rw [Fin.lt_def,hc i k (Finset.mem_range.mp hk),hc i l (Finset.mem_range.mp hl)]
    exact Nat.add_lt_add_left h _
  · intro i j s hs hn k l hk hl
    have ht : T.height i < T.height j := lt_of_not_ge fun h => hn (hs.rigid h).1
    rw [Fin.lt_def,hc i k hk,hc j l hl]
    exact blt _ _ (flt _ _ ht) _ _ hk
end
end OMA.Aux_S_mo_364725.Horn.Table.Root

/-! ## 9. A simplicial realization preserving the old vertex set

A lifted simplex has a chain of charts, compatible occurrences of a common
cell and a weakly increasing sequence covering its ordered slots. The
vertices alone recover the cell, occurrences and labels. Restriction to a
subface selects the corresponding subset of slots.

Choose the last vertex whose occurrence still needs the ascending closure.
When all are fixed choose the first vertex outside the canonical bottom.
Toggle a copy with the same slot in the improved chart. Its priority is
smaller and the two faces have the same preferred toggle. For inactive
faces use the cone vertex. This gives the matching of Section 7.

Projection keeps a simplex with distinct labels and kills repetitions.
Monotonicity gives the correct orientation. For a repeated pair the only
possibly surviving terms have opposite signs. Thus projection commutes
with the boundary and the unpaired simplices recover the exact table.
-/
namespace OMA.Aux_S_mo_364725.Horn.Table.Root
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m}
namespace Place
variable (P : R.Place M)
def pt {c : C} (p : R.Occ c) (l : ℕ) := P.code p.j (atSlot p.s l)

structure Lift (s : F M) (c : C) where
  p : Fin M → R.Occ c
  l : Fin M → ℕ
  k : ℕ
  card : ∀ v, (p v).s.card = k
  image : s.image l = Finset.range k
  actual : ∀ v ∈ s, P.pt (p v) (l v) = v
  rel : ∀ v ∈ s, ∀ w ∈ s, v ≤ w → (p v).Rel (p w)
  mono : MonotoneOn l s

variable {P} {s t : F M} {c e : C} {v w : Fin M}

theorem pt_bound {q : R.Occ c} {i : ℕ} (hi : i < q.s.card) :
    atSlot q.s i < width m q.j :=
  Finset.mem_range.mp (q.bounded (at_mem hi))

theorem pt_strict (P : R.Place M) (q : R.Occ c) :
    StrictMonoOn (P.pt q) ↑(Finset.range q.s.card) := by
  intro i hi j hj h
  exact P.mono _ (q.bounded (at_mem (Finset.mem_range.mp hi)))
    (q.bounded (at_mem (Finset.mem_range.mp hj))) (at_strict _ hi hj h)

theorem pt_le {p q : R.Occ c} (h : p.Rel q) {i j : ℕ} (hi : i < p.s.card)
    (hj : j < q.s.card) (hl : i ≤ j) : P.pt p i ≤ P.pt q j := by
  by_cases he : p.j=q.j
  · have heq := h.rigid (by rw [he])
    subst q
    exact (P.pt_strict p).monotoneOn (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hl
  obtain ⟨t,ht,_⟩ := h
  exact (P.lt _ _ _ ht he _ _ (pt_bound hi) (pt_bound hj)).le

namespace Lift
variable (L : P.Lift s c)
include L

theorem lt (hv : v ∈ s) : L.l v < L.k :=
  Finset.mem_range.mp (L.image ▸ Finset.mem_image_of_mem L.l hv : L.l v ∈ Finset.range L.k)

theorem bound (hv : v ∈ s) : L.l v < (L.p v).s.card := by rw [L.card]; exact L.lt hv

theorem ch (hv : v ∈ s) : (L.p v).j = P.chart v :=
  (P.ch _ _ (pt_bound (L.bound hv))).symm.trans (congrArg P.chart (L.actual v hv))

theorem sl (hv : v ∈ s) : atSlot (L.p v).s (L.l v) = P.slot v :=
  (P.sl _ _ (pt_bound (L.bound hv))).symm.trans (congrArg P.slot (L.actual v hv))

theorem safe (hv : v ∈ s) : v ≠ P.apex ∧ v ≠ P.v ∧ v ≠ P.w := by
  have h := P.safe _ _ (pt_bound (L.bound hv))
  rw [show P.code _ _ = v from L.actual v hv] at h
  exact h

theorem size (hc : c ≠ 0) : L.k = T.size c := by
  exact (L.card P.apex).symm.trans ((L.p P.apex).card hc)

theorem ok : T.ok c := by
  have h := R.valid (L.p P.apex).ok
  rw [(L.p P.apex).he] at h
  exact h.ok

theorem card_le : L.k ≤ s.card := by
  rw [← Finset.card_range L.k,← L.image]
  exact Finset.card_image_le

theorem nonempty (hc : c ≠ 0) : s.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le ((L.size hc).symm ▸ T.pos _ L.ok hc) L.card_le)

theorem view (hv : v ∈ s) (hw : w ∈ s) (hle : v ≤ w) {u : S}
    (hu : R.Link (P.chart v) (P.chart w) u) :
    atSlot (L.p v).s (L.l w) = atSlot u (P.slot w) := by
  rw [← L.ch hv,← L.ch hw] at hu
  obtain ⟨a,ha,h1⟩ := L.rel v hv w hw hle
  have he := hu.uniq ha
  subst a
  rw [h1,push_at (by rw [hu.card]; exact (L.p w).bounded) (L.bound hw),L.sl hw]

theorem link (hv : v ∈ s) (hw : w ∈ s) (hle : v ≤ w) :
    ∃ u, R.Link (P.chart v) (P.chart w) u := by
  rw [← L.ch hv,← L.ch hw]
  obtain ⟨a,ha,_⟩ := L.rel v hv w hw hle
  exact ⟨a,ha⟩

theorem first_sub (K : P.Lift s e) (hv : v ∈ s) (hle : ∀ w ∈ s, v ≤ w) :
    (L.p v).s ⊆ (K.p v).s := by
  intro i hi
  have hr : rk (L.p v).s i ∈ s.image L.l := by
    rw [L.image,← L.card v]
    exact Finset.mem_range.mpr (Slot.bound hi)
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hr
  obtain ⟨u,hu⟩ := L.link hv hw (hle w hw)
  have h := (L.view hv hw (hle w hw) hu).trans (K.view hv hw (hle w hw) hu).symm
  rw [he,at_rk hi] at h
  rw [h]
  exact at_mem (by rw [K.card]; exact K.lt hw)

theorem first_eq (K : P.Lift s e) (hv : v ∈ s) (hle : ∀ w ∈ s, v ≤ w) :
    (L.p v).s = (K.p v).s :=
  Finset.Subset.antisymm (L.first_sub K hv hle) (K.first_sub L hv hle)

theorem uniq (K : P.Lift s e) (hs : s.Nonempty) : c=e := by
  let v := s.min' hs
  have hv : v ∈ s := s.min'_mem hs
  have h := (L.p v).he.symm
  rw [L.first_eq K hv (fun _ hw => Finset.min'_le _ _ hw),L.ch hv,← K.ch hv] at h
  exact h.trans (K.p v).he

theorem consistent (K : P.Lift s c) (hw : w ∈ s) :
    L.p w = K.p w ∧ L.l w = K.l w := by
  let hs := (show s.Nonempty from ⟨w,hw⟩)
  let v := s.min' hs
  have hv : v ∈ s := s.min'_mem hs
  have hle : ∀ w ∈ s, v ≤ w := fun _ hw => Finset.min'_le _ _ hw
  obtain ⟨a,ha,h1⟩ := L.rel _ hv _ hw (hle _ hw)
  obtain ⟨b,hb,h2⟩ := K.rel _ hv _ hw (hle _ hw)
  have he := L.first_eq K hv hle
  have hsub : (L.p w).s ⊆ Finset.range a.card := by rw [ha.card]; exact (L.p w).bounded
  have hsub' : (K.p w).s ⊆ Finset.range b.card := by rw [hb.card]; exact (K.p w).bounded
  rw [L.ch hv,L.ch hw] at ha
  rw [K.ch hv,K.ch hw] at hb
  have hab := ha.uniq hb
  subst b
  rw [h1,h2] at he
  have heq : L.p w = K.p w := by
    apply Occ.eq ((L.ch hw).trans (K.ch hw).symm)
    apply Finset.coe_injective
    apply ((at_strict a).injOn.image_eq_image_iff hsub hsub').mp
    simpa only [push,Finset.coe_image] using congrArg (fun u : S => (u : Set ℕ)) he
  refine ⟨heq,?_⟩
  have h := (L.sl hw).trans (K.sl hw).symm
  have hl := L.bound hw
  rw [heq] at h hl
  exact (at_strict _).injOn (Finset.mem_range.mpr hl) (Finset.mem_range.mpr (K.bound hw)) h
end Lift
end Place
end
end OMA.Aux_S_mo_364725.Horn.Table.Root

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m} {P : R.Place M}
variable {s t : F M} {c e : C} {v w : Fin M}
namespace Lift
variable (L : P.Lift s c)
include L

theorem part (ht : t ⊆ s) : t.image L.l ⊆ Finset.range L.k := by
  rw [← L.image]; exact Finset.image_mono _ ht

def cut (ht : t ⊆ s) (v : Fin M) :
    R.Occ (T.chooseFace (Finset.range L.k) c (t.image L.l)) where
  j := (L.p v).j
  s := push (L.p v).s (t.image L.l)
  ok := R.mono (L.p v).ok (push_sub (by rw [L.card]; exact L.part ht))
  he := by
    rw [R.restrictPush (L.p v).ok (by rw [L.card]; exact L.part ht),L.card,(L.p v).he]

def shrink (ht : t ⊆ s) : P.Lift t (T.chooseFace (Finset.range L.k) c (t.image L.l)) where
  p := L.cut ht
  l := fun v => rk (t.image L.l) (L.l v)
  k := (t.image L.l).card
  card v := push_card (a:=(L.p v).s) (by rw [L.card]; exact L.part ht)
  image := by rw [← ranks (t.image L.l),Finset.image_image]; rfl
  actual v hv := by
    have hm := Finset.mem_image_of_mem L.l hv
    change P.code _ (atSlot (push (L.p v).s (t.image L.l)) _) = _
    rw [push_at (by rw [L.card]; exact L.part ht) (Slot.bound hm),at_rk hm]
    exact L.actual v (ht hv)
  rel v hv w hw hle := by
    obtain ⟨a,ha,h⟩ := L.rel v (ht hv) w (ht hw) hle
    refine ⟨a,ha,?_⟩
    change push (L.p v).s _ = push a (push (L.p w).s _)
    rw [h,push_assoc (by rw [ha.card]; exact (L.p w).bounded) (by rw [L.card]; exact L.part ht)]
  mono := by
    intro v hv w hw hvw
    exact (strict _).monotoneOn (Finset.mem_image_of_mem _ hv) (Finset.mem_image_of_mem _ hw)
      (L.mono (ht hv) (ht hw) hvw)

theorem real : T.Real (Finset.range L.k) c :=
  ⟨L.ok,fun h => by rw [Finset.card_range,L.size h]⟩

theorem sub (ht : t ⊆ s) (K : P.Lift t e) :
    e = T.chooseFace (Finset.range L.k) c (t.image L.l) := by
  by_cases h : t.Nonempty
  · exact K.uniq (L.shrink ht) h
  have he : ∀ a, P.Lift t a → a = 0 :=
    fun a A => Classical.byContradiction fun hn => h (A.nonempty hn)
  exact (he _ K).trans (he _ (L.shrink ht)).symm

theorem equal_label (K : P.Lift s e) : c=e := by
  have he := L.sub (Finset.Subset.refl _) K
  rw [L.image,T.self] at he
  exact he.symm

theorem sub_zero (ht : t ⊆ s) (K : P.Lift t e) (hc : c=0) : e=0 := by
  rw [L.sub ht K]
  exact (L.real.sub (L.part ht)).2.1 hc

theorem image_same (ht : t ⊆ s) (h : t.image L.l = Finset.range L.k) :
    ∃ A : P.Lift t c, (∀ v, A.p v = L.p v) ∧ (∀ v, A.l v = L.l v) :=
  ⟨⟨L.p,L.l,L.k,L.card,h,fun v hv => L.actual v (ht hv),
    fun v hv w hw => L.rel v (ht hv) w (ht hw),L.mono.mono ht⟩,fun _ => rfl,fun _ => rfl⟩

theorem same (ht : t ⊆ s) (K : P.Lift t e) (hc : e ≠ 0) (hs : T.size c ≤ T.size e) :
    c=e ∧ t.image L.l = Finset.range L.k := by
  have hn : c ≠ 0 := fun h => hc (L.sub_zero ht K h)
  have he := L.sub ht K
  have hh := (L.real.sub (L.part ht)).1
  rw [← he] at hh
  have hsize := hh.size hc
  have hi : t.image L.l = Finset.range L.k := Finset.eq_of_subset_of_card_le (L.part ht)
    (by rw [Finset.card_range,L.size hn,← hsize]; exact hs)
  rw [hi,T.self] at he
  exact ⟨he.symm,hi⟩

theorem flag (hv : v ∈ s) {F : T.Flag} (h : P.chart v = some F) :
    (L.p v).s ⊆ T.slots F.c ∧ T.chooseFace (T.slots F.c) F.c (L.p v).s = c := by
  have h1 := (L.p v).ok
  have h2 := (L.p v).he
  rw [L.ch hv,h] at h1 h2
  exact ⟨h1,h2⟩

theorem private_part (hv : v ∈ s) {F : T.Flag} (h : P.chart v = some F)
    {i : I} (he : T.arm c = some i) : F.color = i := by
  have hn : c ≠ 0 := by intro h; simp [h,T.arm0] at he
  obtain ⟨h1,h2⟩ := L.flag hv h
  have ha : T.Arrow c F.c (L.p v).s := ⟨L.ok,hn,F.arr_id.ox,F.arr_id.nx,h1,h2⟩
  exact F.single _ _ F.id i (ha.part he)

theorem same_arm (hv : v ∈ s) (hw : w ∈ s) {F G : T.Flag}
    (h : P.chart v = some F) (g : P.chart w = some G) : F.color = G.color := by
  rcases le_total v w with hle|hle
  · obtain ⟨a,ha⟩ := L.link hv hw hle
    rw [h,g] at ha
    exact Flag.Ext.color ha
  obtain ⟨a,ha⟩ := L.link hw hv hle
  rw [h,g] at ha
  exact (Flag.Ext.color ha).symm

end Lift
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m} {P : R.Place M}
variable {s t : F M} {c : C} {v w : Fin M} {p q : R.Occ c} {i j : ℕ}

def Coupled (p : R.Occ c) (i : ℕ) (q : R.Occ c) (j : ℕ) :=
  (p.Rel q ∧ i ≤ j) ∨ (q.Rel p ∧ j ≤ i)

theorem Coupled.symm (h : Coupled p i q j) : Coupled q j p i := Or.symm h

theorem Coupled.ordered (h : Coupled p i q j) (hi : i < p.s.card) (hj : j < q.s.card)
    (hle : P.pt p i ≤ P.pt q j) : p.Rel q ∧ i ≤ j := by
  rcases h with h|⟨h,h'⟩
  · exact h
  have he := le_antisymm hle (pt_le h hj hi h')
  have hc : p.j = q.j :=
    (P.ch _ _ (pt_bound hi)).symm.trans ((congrArg P.chart he).trans (P.ch _ _ (pt_bound hj)))
  have heq := h.rigid (by rw [hc])
  subst q
  exact ⟨.refl _,le_of_eq ((P.pt_strict p).injOn (Finset.mem_range.mpr hi)
    (Finset.mem_range.mpr hj) he)⟩

namespace Lift
variable (L : P.Lift s c)
include L

theorem coupled (hv : v ∈ s) (hw : w ∈ s) : Coupled (L.p v) (L.l v) (L.p w) (L.l w) := by
  rcases le_total v w with h|h
  · exact Or.inl ⟨L.rel _ hv _ hw h,L.mono hv hw h⟩
  · exact Or.inr ⟨L.rel _ hw _ hv h,L.mono hw hv h⟩

theorem enlarge (hv : v ∈ s) (q : R.Occ c) (hq : q.s.card = L.k)
    (hw : P.pt q (L.l v) = w)
    (hc : ∀ u ∈ s, Coupled (L.p u) (L.l u) q (L.l v)) :
    ∃ K : P.Lift (insert w s) c, K.p w = q ∧ K.l w = L.l v ∧
      (∀ u ∈ s, K.p u = L.p u ∧ K.l u = L.l u) := by
  by_cases hs : w ∈ s
  · rw [Finset.insert_eq_of_mem hs]
    have hb : L.l v < q.s.card := by rw [hq]; exact L.lt hv
    have he : P.pt (L.p w) (L.l w) = P.pt q (L.l v) := (L.actual _ hs).trans hw.symm
    obtain ⟨ha,hl⟩ := (hc w hs).ordered (L.bound hs) hb he.le
    obtain ⟨ha',hl'⟩ := (hc w hs).symm.ordered hb (L.bound hs) he.ge
    have h1 : (L.p w).j = q.j := (L.ch hs).trans
      ((congrArg P.chart hw).symm.trans (P.ch _ _ (pt_bound hb)))
    exact ⟨L,ha.rigid (by rw [h1]),le_antisymm hl hl',fun _ _ => ⟨rfl,rfl⟩⟩
  let b := Function.update L.p w q
  let a := Function.update L.l w (L.l v)
  have old (u : Fin M) (hu : u ∈ s) : b u = L.p u ∧ a u = L.l u := by
    have hn : u ≠ w := by rintro rfl; contradiction
    simp [a,b,hn]
  have hw1 : b w = q := by simp [b]
  have hw2 : a w = L.l v := by simp [a]
  have hcard (u : Fin M) : (b u).s.card = L.k := by
    by_cases h : u=w
    · rw [h,hw1,hq]
    simp [b,h,L.card]
  have him : (insert w s).image a = Finset.range L.k := by
    have he : s.image a = s.image L.l := Finset.image_congr fun i hi => (old i hi).2
    rw [Finset.image_insert,he,hw2,Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hv),L.image]
  have hact (u : Fin M) (hu : u ∈ insert w s) : P.pt (b u) (a u) = u := by
    rcases Finset.mem_insert.mp hu with rfl|h
    · rw [hw1,hw2,hw]
    rw [(old _ h).1,(old _ h).2,L.actual u h]
  have hb (u : Fin M) (hu : u ∈ insert w s) : a u < (b u).s.card := by
    rw [hcard,← Finset.mem_range,← him]
    exact Finset.mem_image_of_mem _ hu
  have hpair (u : Fin M) (hu : u ∈ insert w s) (y : Fin M) (hy : y ∈ insert w s) :
      Coupled (b u) (a u) (b y) (a y) := by
    rcases Finset.mem_insert.mp hu with rfl|hu1 <;> rcases Finset.mem_insert.mp hy with rfl|hy1
    · exact Or.inl ⟨.refl _,le_rfl⟩
    · rw [hw1,hw2,(old _ hy1).1,(old _ hy1).2]
      exact (hc _ hy1).symm
    · rw [hw1,hw2,(old _ hu1).1,(old _ hu1).2]
      exact hc _ hu1
    rw [(old _ hu1).1,(old _ hu1).2,(old _ hy1).1,(old _ hy1).2]
    exact L.coupled hu1 hy1
  have hh (u : Fin M) (hu : u ∈ insert w s) (y : Fin M) (hy : y ∈ insert w s) (he : u ≤ y) :
      (b u).Rel (b y) ∧ a u ≤ a y :=
    (hpair u hu y hy).ordered (P:=P) (hb u hu) (hb y hy) (by rw [hact _ hu,hact _ hy]; exact he)
  exact ⟨⟨b,a,L.k,hcard,him,hact,fun u hu y hy he => (hh u hu y hy he).1,
    fun _ hu _ hy he => (hh _ hu _ hy he).2⟩,hw1,hw2,old⟩

theorem shrink_dup (hv : v ∈ s) (hn : v ≠ w) (he : L.l w = L.l v) :
    (s.erase w).image L.l = Finset.range L.k := by
  rw [← L.image]
  apply Finset.Subset.antisymm (Finset.image_mono _ (Finset.erase_subset ..))
  intro i hi
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  by_cases h : u=w
  · rw [h,he]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hn,hv⟩)
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hu⟩)

end Lift
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m} {P : R.Place M}
variable {s t : F M} {c : C} {v w : Fin M} {p q : R.Occ c}

def score (v : Fin M) (p : R.Occ c) :=
  if p.fixed then (if p.bottom then 0 else M-v.val) else M+1+v.val

theorem score_zero : score v p = 0 ↔ p.bottom := by
  have h := v.isLt
  unfold score
  by_cases hp : p.bottom
  · simp [hp,Occ.bottom_fixed hp]
  simp only [hp,if_false,iff_false]
  split <;> omega

theorem score_bound (v : Fin M) (p : R.Occ c) : score v p ≤ 2*M := by
  have h := v.isLt
  unfold score
  split_ifs <;> omega

theorem score_unique (h : score v p = score w q) (hp : score v p ≠ 0) : v=w := by
  have h1 := v.isLt
  have h2 := w.isLt
  unfold score at *
  apply Fin.ext
  split_ifs at * <;> omega

def Jump (p q : R.Occ c) :=
  if p.fixed then q.bottom ∧ ∀ r, r.fixed → q.Rel r
  else q.fixed ∧ p.Rel q ∧ ∀ r, p.Rel r → r.fixed → q.Rel r

theorem jump_exists (p : R.Occ c) (hc : c ≠ 0) : ∃ q, Jump p q := by
  unfold Jump
  by_cases hp : p.fixed
  · simp only [hp,↓reduceIte]
    exact Occ.core_exists R (by rw [← p.he]; exact (R.valid p.ok).ok) hc
  simp only [hp,↓reduceIte]
  exact p.close_exists hc

namespace Jump
theorem uniq {r : R.Occ c} (h : Jump p q) (g : Jump p r) : q=r := by
  unfold Jump at h g
  split_ifs at h g
  · exact Occ.bottom_min (h.2 r (Occ.bottom_fixed g.1)) g.1
  · rcases le_total (T.height q.j) (T.height r.j) with hl|hl
    · exact ((g.2.2 _ h.2.1 h.1).rigid hl).symm
    exact (h.2.2 _ g.2.1 g.1).rigid hl

theorem lower (h : Jump p q) (hp : 0 < score v p) (w : Fin M) : score w q < score v p := by
  unfold Jump at h
  split at h
  · rw [score_zero.mpr h.1]; exact hp
  · next hn =>
    rw [score,if_pos h.1,score,if_neg hn]
    split <;> omega

theorem adjacent (h : Jump p q) (_hp : 0 < score v p) {r : R.Occ c}
    (hmax : score w r ≤ score v p) {i j : ℕ}
    (he : w ≤ v → r.Rel p ∧ i ≤ j) (he' : v ≤ w → p.Rel r ∧ j ≤ i) :
    Coupled r i q j := by
  unfold Jump at h
  split at h
  · next hf =>
    have hr : r.fixed := by
      by_contra hnf
      rw [score,if_neg hnf,score,if_pos hf] at hmax
      split at hmax <;> omega
    rcases le_total v w with hvw|hvw
    · exact Or.inr ⟨h.2 _ hr,(he' hvw).2⟩
    by_cases hbot : r.bottom
    · have hh := Occ.bottom_min (h.2 _ hr) hbot
      rw [hh]
      exact Or.inl ⟨.refl _,(he hvw).2⟩
    rw [score,if_pos hr,if_neg hbot,score,if_pos hf] at hmax
    have hle : v ≤ w := by split at hmax <;> omega
    exact Or.inr ⟨h.2 _ hr,(he' hle).2⟩
  · next hf =>
    rcases le_or_gt w v with hw|hw
    · exact Or.inl ⟨(he hw).1.trans h.2.1,(he hw).2⟩
    have hr : r.fixed := by
      by_contra hnf
      rw [score,if_neg hnf,score,if_neg hf] at hmax
      omega
    exact Or.inr ⟨h.2.2 _ (he' hw.le).1 hr,(he' hw.le).2⟩
end Jump

namespace Lift
variable (L : P.Lift s c)
def value (v : Fin M) := score v (L.p v)
def level := s.sup L.value
def Pick (w : Fin M) : Prop :=
  ∃ v ∈ s, L.value v = L.level ∧ 0 < L.level ∧
    ∃ q, Jump (L.p v) q ∧ P.pt q (L.l v) = w

def Decision (k : ℕ) (o : Option (Fin M)) :=
  L.level = k ∧ match o with | none => k=0 | some w => L.Pick w

include L

theorem limit : L.level ≤ 2*M := Finset.sup_le (fun v _ => score_bound v _)
theorem le (hv : v ∈ s) : L.value v ≤ L.level := Finset.le_sup hv

theorem has (hc : c ≠ 0) : ∃ o, L.Decision L.level o := by
  by_cases h : L.level = 0
  · exact ⟨none,rfl,h⟩
  obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_sup s (L.nonempty hc) L.value
  obtain ⟨q,hq⟩ := jump_exists (L.p v) hc
  exact ⟨some (P.pt q (L.l v)),rfl,v,hv,he.symm,Nat.pos_of_ne_zero h,q,hq,rfl⟩

theorem insertion (hc : c ≠ 0) (hp : L.Pick w) :
    ∃ K : P.Lift (insert w s) c, K.Decision L.level (some w) ∧
      ∃ v ∈ s, v ≠ w ∧ K.l v = K.l w ∧ K.value w < L.level := by
  obtain ⟨v,hv,he,hl,q,hq,hw⟩ := hp
  have hm : 0 < score v (L.p v) := hl.trans_le he.ge
  have hcmp (u : Fin M) (hu : u ∈ s) : Coupled (L.p u) (L.l u) q (L.l v) :=
    hq.adjacent hm ((L.le hu).trans he.ge)
      (fun h => ⟨L.rel _ hu _ hv h,L.mono hu hv h⟩)
      (fun h => ⟨L.rel _ hv _ hu h,L.mono hv hu h⟩)
  obtain ⟨K,hkw,hlw,hrest⟩ := L.enlarge hv q ((q.card hc).trans (L.size hc).symm) hw hcmp
  have hlt : K.value w < L.level := by
    rw [value,hkw,← he]
    exact hq.lower hm w
  have hval (u : Fin M) (hu : u ∈ s) : K.value u = L.value u := by
    rw [value,(hrest _ hu).1]; rfl
  have hkv : K.value v = L.level := (hval v hv).trans he
  have hmem : v ∈ insert w s := Finset.mem_insert_of_mem hv
  have hlev : K.level = L.level := by
    apply le_antisymm _ (hkv ▸ K.le hmem)
    apply Finset.sup_le
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hlt.le
    rw [hval _ hu]
    exact L.le hu
  refine ⟨K,⟨hlev,v,hmem,hkv.trans hlev.symm,hlev.symm ▸ hl,q,?_,?_⟩,
    v,hv,fun h => hlt.ne (h ▸ hkv),?_,hlt⟩
  · rw [(hrest v hv).1]; exact hq
  · rw [(hrest v hv).2,hw]
  rw [hlw,(hrest v hv).2]
end Lift
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place.Lift
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m} {P : R.Place M}
variable {s t : F M} {c e : C} {v w : Fin M} {o b : Option (Fin M)} {k r : ℕ}
variable {L : P.Lift s c} {K : P.Lift t c}

theorem under (ht : t ⊆ s) (hc : c ≠ 0) (L : P.Lift s c) (K : P.Lift t c)
    (hv : v ∈ t) : L.p v = K.p v ∧ L.l v = K.l v := by
  have he := (L.same ht K hc le_rfl).2
  obtain ⟨A,hp,hl⟩ := L.image_same ht he
  rw [← hp v,← hl v]
  exact A.consistent K hv

theorem value_under (ht : t ⊆ s) (hc : c ≠ 0) (L : P.Lift s c) (K : P.Lift t c)
    (hv : v ∈ t) : L.value v = K.value v := by
  rw [value,(under ht hc L K hv).1]; rfl

theorem level_under (ht : t ⊆ s) (hc : c ≠ 0) (L : P.Lift s c) (K : P.Lift t c) :
    K.level ≤ L.level := by
  refine Finset.sup_le ?_
  intro v hv
  rw [← value_under ht hc L K hv]
  exact L.le (ht hv)

theorem pick_under (ht : t ⊆ s) (hc : c ≠ 0) (he : K.level = L.level)
    (hk : K.Pick w) : L.Pick w := by
  obtain ⟨v,hv,h1,h2,q,hq,h3⟩ := hk
  refine ⟨v,ht hv,(value_under ht hc L K hv).trans (h1.trans he),
    h2.trans_le he.le,q,?_,?_⟩
  · rw [(under ht hc L K hv).1]; exact hq
  rw [(under ht hc L K hv).2,h3]

theorem pick_uniq (h1 : L.Pick v) (h2 : L.Pick w) : v=w := by
  obtain ⟨a,ha,h1,hp,p,hp',hv⟩ := h1
  obtain ⟨b,hb,h2,_,q,hq',hw⟩ := h2
  have he : a=b := score_unique (p:=L.p a) (q:=L.p b) (h1.trans h2.symm)
    (ne_of_gt (hp.trans_le h1.ge))
  subst b
  rw [← hv,← hw,hp'.uniq hq']

theorem dec_under (ht : t ⊆ s) (hc : c ≠ 0) (hL : L.Decision k o)
    (hK : K.Decision r b) : r < k ∨ r=k ∧ b=o := by
  rcases lt_or_eq_of_le ((hK.1.ge.trans (level_under ht hc L K)).trans hL.1.le) with h|h
  · exact Or.inl h
  subst r
  have he := hK.1.trans hL.1.symm
  refine Or.inr ⟨rfl,?_⟩
  cases b <;> cases o
  · rfl
  · next w =>
    obtain ⟨_,_,_,hl,_⟩ := (show L.Pick w from hL.2)
    exact (hl.ne (Eq.trans (show k=0 from hK.2).symm hL.1.symm)).elim
  · next v =>
    obtain ⟨_,_,_,hl,_⟩ := (show K.Pick v from hK.2)
    exact (hl.ne (Eq.trans (show k=0 from hL.2).symm hK.1.symm)).elim
  · next v w => exact congrArg some (pick_uniq (pick_under ht hc he hK.2) hL.2)

theorem dup (hc : c ≠ 0) (hw : w ∈ s) (hp : L.Pick w) :
    ∃ v ∈ s, v ≠ w ∧ L.l v = L.l w ∧ L.value w < L.level := by
  have h := L.insertion hc hp
  rw [Finset.insert_eq_of_mem hw] at h
  obtain ⟨A,_,v,hv,hn,h1,h2⟩ := h
  rw [(A.consistent L hv).2,(A.consistent L hw).2] at h1
  rw [value,(A.consistent L hw).1] at h2
  exact ⟨v,hv,hn,h1,h2⟩

theorem deletion (hc : c ≠ 0) (hw : w ∈ s) (hp : L.Pick w) :
    ∃ K : P.Lift (s.erase w) c, K.Decision L.level (some w) := by
  obtain ⟨b,hb,hn,hx,hlt⟩ := dup hc hw hp
  obtain ⟨K,hp',hl⟩ := L.image_same (Finset.erase_subset _ _) (L.shrink_dup hb hn hx.symm)
  obtain ⟨v,hv,h1,h2,q,hq,h3⟩ := hp
  have hne : v ≠ w := by intro h; subst v; exact hlt.ne h1
  have hm := Finset.mem_erase.mpr ⟨hne,hv⟩
  have he : K.value v = L.level := by rw [value,hp']; exact h1
  have hk := le_antisymm (level_under (Finset.erase_subset _ _) hc L K)
    (le_trans he.ge (K.le hm))
  refine ⟨K,hk,v,hm,he.trans hk.symm,h2.trans_le hk.ge,q,?_,?_⟩
  · rw [hp']; exact hq
  rw [hl,h3]

def rank (M a k : ℕ) := a * (2*M+1) + k

theorem rank_lt {M a b k r : ℕ} (h : a < b) (hk : k ≤ 2*M) :
    rank M a k < rank M b r := by
  have hm := Nat.mul_le_mul_right (2*M+1) h
  rw [Nat.succ_mul] at hm
  unfold rank
  omega

theorem decision_sub {K : P.Lift t e} (ht : t ⊆ s) (hc : c ≠ 0) (he : e ≠ 0)
    (hL : L.Decision k o) (hK : K.Decision r b) :
    rank M (T.size e) r < rank M (T.size c) k ∨
      rank M (T.size e) r = rank M (T.size c) k ∧ b=o := by
  rcases lt_or_ge (T.size e) (T.size c) with h|h
  · exact Or.inl (rank_lt h (hK.1.ge.trans K.limit))
  have hce := (L.same ht K he h).1
  subst e
  rcases dec_under ht hc hL hK with h|⟨rfl,h⟩
  · exact Or.inl (Nat.add_lt_add_left h _)
  exact Or.inr ⟨rfl,h⟩
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place.Lift

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m}
variable (P : R.Place M) {s t : F M} {c e : C} {v w : Fin M}

def X : CX M := Finset.univ.filter (fun s =>
  (∃ c, Nonempty (P.Lift s c)) ∨ Nonempty (P.Lift (s.erase P.apex) 0))

variable {P}
theorem Lift.mem (L : P.Lift s c) : s ∈ P.X :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨_,⟨L⟩⟩⟩

theorem mem_X {s : F M} (h : s ∈ P.X) :
    (∃ c, Nonempty (P.Lift s c)) ∨ Nonempty (P.Lift (s.erase P.apex) 0) :=
  (Finset.mem_filter.mp h).2

theorem in_cone (L : P.Lift (s.erase P.apex) 0) : s ∈ P.X :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨L⟩⟩

theorem X_closed (P : R.Place M) : OMA.Aux_S_mo_364725.Closed P.X := by
  intro s hs t ht
  rcases mem_X hs with ⟨c,⟨L⟩⟩|⟨L⟩
  · exact (L.shrink ht).mem
  obtain ⟨L⟩ := L
  have hu := Finset.erase_subset_erase P.apex ht
  have hh := L.shrink hu
  rw [L.sub_zero hu hh rfl] at hh
  exact in_cone hh

def Inactive (P : R.Place M) (s : F M) : Prop := Nonempty (P.Lift (s.erase P.apex) 0)

theorem Lift.no_apex (L : P.Lift s c) : P.apex ∉ s := fun h => (L.safe h).1 rfl

theorem Lift.inactive_iff (L : P.Lift s c) : P.Inactive s ↔ c = 0 := by
  unfold Inactive
  rw [Finset.erase_eq_of_notMem L.no_apex]
  exact ⟨fun ⟨K⟩ => L.equal_label K,fun h => h ▸ ⟨L⟩⟩

theorem Inactive.mono (h : P.Inactive s) (ht : t ⊆ s) : P.Inactive t := by
  obtain ⟨L⟩ := h
  have hu := Finset.erase_subset_erase P.apex ht
  have hh := L.shrink hu
  rw [L.sub_zero hu hh rfl] at hh
  exact ⟨hh⟩

theorem Inactive.insert (h : P.Inactive s) : P.Inactive (Insert.insert P.apex s) := by
  simpa [Inactive] using h
theorem Inactive.erase (h : P.Inactive s) : P.Inactive (s.erase P.apex) :=
  h.mono (Finset.erase_subset ..)
theorem Inactive.mem (h : P.Inactive s) : s ∈ P.X := h.elim fun L => in_cone L

def Mark (P : R.Place M) (s : F M) (r : ℕ) (o : Option (Fin M)) :=
  (P.Inactive s ∧ r=0 ∧ o=some P.apex) ∨
  ∃ c, c ≠ 0 ∧ ∃ L : P.Lift s c, ∃ k, L.Decision k o ∧ r = Lift.rank M (T.size c) k

theorem marked (hs : s ∈ P.X) : ∃ p : ℕ × Option (Fin M), P.Mark s p.1 p.2 := by
  by_cases h : P.Inactive s
  · exact ⟨(0,some P.apex),Or.inl ⟨h,rfl,rfl⟩⟩
  obtain ⟨c,⟨L⟩⟩ := (mem_X hs).resolve_right h
  have hc := mt L.inactive_iff.mpr h
  obtain ⟨o,ho⟩ := L.has hc
  exact ⟨(_,o),Or.inr ⟨c,hc,L,L.level,ho,rfl⟩⟩

def tag (P : R.Place M) (s : F M) : ℕ × Option (Fin M) :=
  if h : s ∈ P.X then Classical.choose (marked h) else (0,none)

theorem tag_spec (h : s ∈ P.X) : P.Mark s (P.tag s).1 (P.tag s).2 := by
  rw [tag,dif_pos h]
  exact Classical.choose_spec (marked h)

namespace Mark
variable {a b : ℕ} {o u : Option (Fin M)}

theorem sub (h : P.Mark s a o) (g : P.Mark t b u) (ht : t ⊆ s) :
    b < a ∨ b=a ∧ u=o := by
  rcases h with ⟨h,rfl,rfl⟩|⟨c,hc,L,k,hl,rfl⟩ <;>
    rcases g with ⟨g,rfl,rfl⟩|⟨e,he,K,l,hk,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (he (K.inactive_iff.mp (h.mono ht))).elim
  · exact Or.inl (by simpa [Lift.rank] using (Lift.rank_lt (M:=M) (r:=k) (k:=0) (T.pos _ L.ok hc) (by omega)))
  · exact Lift.decision_sub ht hc he hl hk

theorem eq_tag (h : P.Mark s a o) (hs : s ∈ P.X) : P.tag s = (a,o) := by
  have h1 := h.sub (tag_spec hs) (Finset.Subset.refl _)
  have h2 := (tag_spec hs).sub h (Finset.Subset.refl _)
  rcases h1 with h1|⟨ha,ho⟩
  · rcases h2 with h2|h2 <;> omega
  exact Prod.ext ha ho

theorem up (h : P.Mark s a (some v)) : Insert.insert v s ∈ P.X ∧ P.Mark (Insert.insert v s) a (some v) := by
  rcases h with ⟨h,rfl,he⟩|⟨c,hc,L,k,hl,rfl⟩
  · have := Option.some.inj he
    subst v; exact ⟨h.insert.mem,Or.inl ⟨h.insert,rfl,rfl⟩⟩
  obtain ⟨K,hk,_⟩ := L.insertion hc hl.2
  exact ⟨K.mem,Or.inr ⟨_,hc,K,_,hk,by rw [hl.1]⟩⟩

theorem down (h : P.Mark s a (some v)) : P.Mark (s.erase v) a (some v) := by
  by_cases hv : v ∈ s
  · rcases h with ⟨h,rfl,he⟩|⟨c,hc,L,k,hl,rfl⟩
    · have := Option.some.inj he
      subst v; exact Or.inl ⟨h.erase,rfl,rfl⟩
    obtain ⟨K,hk⟩ := Lift.deletion (L:=L) hc hv hl.2
    exact Or.inr ⟨_,hc,K,_,hk,by rw [hl.1]⟩
  rw [Finset.erase_eq_of_notMem hv]
  exact h

end Mark

def matching (P : R.Place M) : Co.Matching P.X where
  closed := P.X_closed
  r s := (P.tag s).1
  pick s := (P.tag s).2
  face _ _ ht h := (tag_spec ht).sub (tag_spec (P.X_closed ht h)) h
  up s hs v hv := by
    have h := tag_spec hs
    rw [hv] at h
    obtain ⟨hi,hi'⟩ := h.up
    rw [hi'.eq_tag hi]
    exact ⟨hi,rfl,rfl⟩
  down t ht v hv := by
    have h := tag_spec ht
    rw [hv] at h
    rw [h.down.eq_tag (P.X_closed ht (Finset.erase_subset ..))]
    exact ⟨rfl,rfl⟩
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open OMA.S_mo_364725
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m}
variable {A : Type} [AddCommGroup A]
variable (P : R.Place M) {s t : F M} {c e : C} {v w : Fin M}

def Basic (s : F M) (c : C) := c ≠ 0 ∧ Nonempty (P.Lift s c) ∧ T.size c = s.card
def proj (s : F M) : C :=
  if h : ∃ c, P.Basic s c then Classical.choose h else 0

variable {P}
theorem proj_spec (h : P.proj s ≠ 0) : P.Basic s (P.proj s) := by
  unfold proj at h ⊢
  split_ifs with hs
  · exact Classical.choose_spec hs
  exact (h (dif_neg hs)).elim

theorem proj_ok (P : R.Place M) (s : F M) : T.ok (P.proj s) := by
  by_cases h : P.proj s=0
  · rw [h]; exact T.zero
  obtain ⟨L⟩ := (proj_spec h).2.1
  exact L.ok

theorem Inactive.proj_zero (h : P.Inactive s) : P.proj s = 0 := by
  by_contra hn
  obtain ⟨L⟩ := (proj_spec hn).2.1
  exact hn (L.inactive_iff.mp h)

theorem Basic.proj (h : P.Basic s c) : P.proj s = c := by
  obtain ⟨hc,⟨L⟩,hs⟩ := h
  have hex : ∃ c, P.Basic s c := ⟨c,hc,⟨L⟩,hs⟩
  rw [Place.proj,dif_pos hex]
  obtain ⟨K⟩ := (Classical.choose_spec hex).2.1
  exact K.equal_label L

namespace Lift
variable (L : P.Lift s c)
include L

theorem proj_eq (hk : s.card = L.k) : P.proj s = c := by
  by_cases hc : c=0
  · exact (L.inactive_iff.mpr hc).proj_zero.trans hc.symm
  exact Basic.proj ⟨hc,⟨L⟩,(L.size hc).symm.trans hk.symm⟩

theorem proj_zero (hk : L.k < s.card) : P.proj s = 0 := by
  by_contra h
  obtain ⟨hn,⟨K⟩,hs⟩ := proj_spec h
  have he := L.equal_label K
  subst c
  rw [L.size hn,hs] at hk
  exact lt_irrefl _ hk

theorem inj (hk : s.card = L.k) : Set.InjOn L.l s :=
  Finset.card_image_iff.mp (by rw [L.image,Finset.card_range,hk])

theorem label (hk : s.card = L.k) (hv : v ∈ s) : L.l v = rk s v := by
  have h : StrictMonoOn L.l s := fun _ hx _ hy hlt =>
    lt_of_le_of_ne (L.mono hx hy hlt.le) (fun h => hlt.ne (L.inj hk hx hy h))
  have hr := image_rk h hv
  rw [L.image,range_rk (L.lt hv)] at hr
  exact hr

theorem proj_erase (hk : s.card = L.k) (hv : v ∈ s) :
    P.proj (s.erase v) = T.face c (rk s v) := by
  let K := L.shrink (Finset.erase_subset v s)
  have hi : (s.erase v).image L.l = (Finset.range L.k).erase (L.l v) := by
    rw [image_erase (L.inj hk) hv,L.image]
  have hr : (s.erase v).card = K.k := by
    change _ = ((s.erase v).image L.l).card
    rw [hi,Finset.card_erase_of_mem hv,Finset.card_erase_of_mem (Finset.mem_range.mpr (L.lt hv)),
      Finset.card_range,hk]
  rw [K.proj_eq hr,hi,L.real.erase (Finset.mem_range.mpr (L.lt hv)) (Finset.notMem_erase _ _),
    T.self,range_rk (L.lt hv),L.label hk hv]

theorem δ_basic (f : C → A) (hc : c ≠ 0) (hk : s.card = L.k) :
    Co.δ (fun t => f (P.proj t)) s = alt (T.size c) f (T.face c) := by
  unfold Co.δ
  let _ : Inhabited (Fin M) := ⟨P.apex⟩
  have he := sum_rank s (fun j => ((-1:ℤ)^j) • f (T.face c j))
  rw [hk,L.size hc] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro v hv
  dsimp only
  rw [L.proj_erase hk hv]; rfl

theorem has_dup (hk : L.k < s.card) : ∃ v ∈ s, ∃ w ∈ s, v < w ∧ L.l v = L.l w := by
  have h : ¬ Set.InjOn L.l (s : Set (Fin M)) := by
    intro hi
    have he := Finset.card_image_of_injOn hi
    rw [L.image,Finset.card_range] at he
    omega
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨v,hv,w,hw,he,hn⟩ := h
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨v,hv,w,hw,h,he⟩
  exact ⟨w,hw,v,hv,h,he.symm⟩

theorem less_of_dup (hv : v ∈ s) (hw : w ∈ s) (hn : v ≠ w) (he : L.l v = L.l w) :
    L.k < s.card :=
  lt_of_le_of_ne L.card_le (fun h => hn (L.inj h.symm hv hw he))

theorem δ_repeat (f : C → A) (hf : f 0 = 0) (hk : L.k < s.card) :
    Co.δ (fun t => f (P.proj t)) s = 0 := by
  obtain ⟨v,hv,w,hw,hlt,he⟩ := L.has_dup hk
  have hm (a : Fin M) (ha : a ∈ s) (hv' : v ≠ a) (hw' : w ≠ a) :
      P.proj (s.erase a) = 0 := by
    let K := L.shrink (Finset.erase_subset a s)
    have hv'' := Finset.mem_erase.mpr ⟨hv',hv⟩
    have hw'' := Finset.mem_erase.mpr ⟨hw',hw⟩
    exact K.proj_zero (K.less_of_dup hv'' hw'' hlt.ne
      (congrArg (rk ((s.erase a).image L.l)) he))
  let V := L.shrink (Finset.erase_subset v s)
  let W := L.shrink (Finset.erase_subset w s)
  have hv1 := L.shrink_dup hw hlt.ne' he
  have hw1 := L.shrink_dup hv hlt.ne he.symm
  have hv2 : V.k=L.k := by change ((s.erase v).image L.l).card = _; rw [hv1,Finset.card_range]
  have hw2 : W.k=L.k := by change ((s.erase w).image L.l).card = _; rw [hw1,Finset.card_range]
  unfold Co.δ
  rw [← Finset.add_sum_erase _ _ hv,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlt.ne',hw⟩)]
  have hzero : ∑ a ∈ (s.erase v).erase w, sgn s a • f (P.proj (s.erase a)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp ha
    obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h2
    rw [hm a h4 h3.symm h1.symm,hf,smul_zero]
  rw [hzero,add_zero]
  dsimp only
  rcases lt_or_eq_of_le (show L.k ≤ s.card-1 by omega) with h|h
  · rw [V.proj_zero (by rw [hv2,Finset.card_erase_of_mem hv]; exact h),
      W.proj_zero (by rw [hw2,Finset.card_erase_of_mem hw]; exact h),hf,smul_zero,smul_zero,zero_add]
  have hv3 : (s.erase v).card = V.k := by rw [hv2,Finset.card_erase_of_mem hv,h]
  have hw3 : (s.erase w).card = W.k := by rw [hw2,Finset.card_erase_of_mem hw,h]
  have h1 := V.label hv3 (Finset.mem_erase.mpr ⟨hlt.ne',hw⟩)
  have h2 := W.label hw3 (Finset.mem_erase.mpr ⟨hlt.ne,hv⟩)
  change rk ((s.erase v).image L.l) (L.l w) = _ at h1
  change rk ((s.erase w).image L.l) (L.l v) = _ at h2
  rw [hv1,erased_lt hv hlt] at h1
  rw [hw1,erased_ge _ hlt.le,he] at h2
  have h3 := strict s hv hw hlt
  have hs : rk s w = rk s v + 1 := by omega
  have hs' : sgn s w = -sgn s v := by
    change (-1:ℤ)^(rk s w) = -((-1:ℤ)^(rk s v))
    rw [hs,pow_succ,mul_neg_one]
  rw [V.proj_eq hv3,W.proj_eq hw3,hv1,hw1,hs',neg_smul,add_neg_cancel]
end Lift
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m}
variable {A : Type} [AddCommGroup A]
variable {P : R.Place M} {s t : F M} {c : C} {v w : Fin M}

theorem δproj (f : C → A) (hf : f 0 = 0) (hs : s ∈ P.X) :
    Co.δ (fun t => f (P.proj t)) s = alt (T.size (P.proj s)) f (T.face (P.proj s)) := by
  by_cases h : P.Inactive s
  · rw [h.proj_zero,T.size0]
    simp only [alt,Co.δ,Finset.range_zero,Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro v _
    rw [(h.mono (Finset.erase_subset v s)).proj_zero,hf,smul_zero]
  obtain ⟨c,⟨L⟩⟩ := (mem_X hs).resolve_right h
  have hc := mt L.inactive_iff.mpr h
  rcases lt_or_eq_of_le L.card_le with hk|hk
  · rw [L.δ_repeat f hf hk,L.proj_zero hk,T.size0]
    simp [alt]
  rw [L.proj_eq hk.symm]
  exact L.δ_basic f hc hk.symm

theorem upper_zero (hs : s ∈ P.X) (hu : P.matching.Upper s) : P.proj s = 0 := by
  obtain ⟨v,hv,hp⟩ := hu
  have h := tag_spec hs
  change (P.tag s).2 = some v at hp
  rw [hp] at h
  rcases h with ⟨h,_,_⟩|⟨c,hc,L,k,hl,_⟩
  · exact h.proj_zero
  obtain ⟨w,hw,hn,he,_⟩ := Lift.dup (L:=L) hc hv hl.2
  exact L.proj_zero (L.less_of_dup hw hv hn he)

def block (P : R.Place M) (q : R.Occ c) : F M :=
  (Finset.range q.s.card).image (P.pt q)

def blockLift (P : R.Place M) (q : R.Occ c) : P.Lift (P.block q) c where
  p := fun _ => q
  l := rk (P.block q)
  k := q.s.card
  card _ := rfl
  image := by rw [ranks,block,Finset.card_image_of_injOn (P.pt_strict q).injOn,Finset.card_range]
  actual u hu := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    rw [block,image_rk (P.pt_strict q) hi,range_rk (Finset.mem_range.mp hi)]
  rel _ _ _ _ _ := .refl _
  mono := (strict _).monotoneOn

theorem block_proj (P : R.Place M) (q : R.Occ c) : P.proj (P.block q) = c := by
  refine (P.blockLift q).proj_eq ?_
  change ((Finset.range q.s.card).image (P.pt q)).card = q.s.card
  rw [Finset.card_image_of_injOn (P.pt_strict q).injOn,Finset.card_range]

def center (R : T.Root m) (hc : T.ok c) (hn : c ≠ 0) := Classical.choose (Occ.core_exists R hc hn)

def core (P : R.Place M) (c : C) :=
  if h : T.ok c ∧ c ≠ 0 then P.block (center R h.1 h.2) else ∅

theorem core_facts (P : R.Place M) (hc : T.ok c) (hn : c ≠ 0) :
    P.core c ∈ P.X ∧ P.proj (P.core c) = c := by
  rw [core,dif_pos ⟨hc,hn⟩]
  exact ⟨(P.blockLift _).mem,P.block_proj _⟩

theorem critical (hs : s ∈ P.X) (hp : P.matching.pick s = none) :
    P.proj s ≠ 0 ∧ s = P.core (P.proj s) := by
  have h := tag_spec hs
  change (P.tag s).2 = none at hp
  rw [hp] at h
  rcases h with ⟨_,_,h⟩|⟨c,hc,L,k,hl,_⟩
  · contradiction
  have hzero : L.level = 0 := hl.1.trans hl.2
  let q := center R L.ok hc
  have hq : ∀ r, r.fixed → q.Rel r := (Classical.choose_spec (Occ.core_exists R L.ok hc)).2
  have he (v : Fin M) (hv : v ∈ s) : L.p v = q := by
    have hbot : (L.p v).bottom := score_zero.mp (Nat.eq_zero_of_le_zero ((L.le hv).trans hzero.le))
    exact (Occ.bottom_min (hq _ (Occ.bottom_fixed hbot)) hbot).symm
  have hs' : s = P.block q := by
    unfold block
    rw [q.card hc,← L.size hc,← L.image,Finset.image_image]
    symm
    refine (Finset.image_congr (g:=id) ?_).trans Finset.image_id
    intro v hv
    exact (show P.pt q (L.l v) = v by rw [← he v hv,L.actual v hv])
  rw [hs',block_proj,core,dif_pos ⟨L.ok,hc⟩]
  exact ⟨hc,rfl⟩

theorem exactX (P : R.Place M) : ExactC P.X := by
  apply P.matching.reduce
  intro f hu hc
  let a : C → Chr := fun c => if c=0 then 0 else f (P.core c)
  have ha : a 0 = 0 := by simp [a]
  let g := fun s => a (P.proj s)
  have hg (s : F M) (hs : s ∈ P.X) : Co.δ g s = alt (T.size (P.proj s)) a (T.face (P.proj s)) :=
    δproj a ha hs
  have he : ∀ s ∈ P.X, f s = g s := by
    suffices ∀ s ∈ P.X, (f-g) s = 0 from fun s hs => sub_eq_zero.mp (this s hs)
    apply P.matching.detected
    · intro s hs h
      simp [hu s hs h,g,upper_zero hs h,ha]
    · intro s hs h
      obtain ⟨hn,he⟩ := critical hs h
      rw [Pi.sub_apply,sub_eq_zero]
      simp only [g,a,if_neg hn]
      exact congrArg f he
    · intro s hs h
      rw [Co.δ_sub,Pi.sub_apply,hc _ hs,hg _ hs,upper_zero hs h,T.size0]
      simp [alt]
  have ht (c : C) (h : T.ok c) : alt (T.size c) a (T.face c) = 0 := by
    by_cases hn : c=0
    · simp [hn,T.size0,alt]
    obtain ⟨hs,he'⟩ := P.core_facts h hn
    have hv := hg _ hs
    rw [he'] at hv
    rw [← hv,← hc _ hs]
    apply Finset.sum_congr rfl
    intro v _
    rw [he _ (P.X_closed hs (Finset.erase_subset v _))]
  obtain ⟨b,hb,hb'⟩ := T.exact a ha ht
  refine ⟨fun s => b (P.proj s),fun s hs => ?_⟩
  rw [he s hs,δproj b hb hs]
  exact hb' _ (P.proj_ok _)
end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

/-! ## 10. The old simplex and the modular test

Read the old lists in vertex order and identify their signed sums with
the matrix of Section 2. Preserve every old face of size at most d and the
selected faces of size d+1. Cone off the inactive subcomplex.

For a prime p, take values in the quotient of the old row space by the
column image modulo p. The old coordinate classes extend to a cocycle away
from the private p-attachments. Pairing with a filling that avoids those
attachments proves that the projected boundary belongs to the column image.
-/
namespace OMA.Aux_S_mo_364725.Horn
open Classical Slot
noncomputable section
variable {I : Type} {m d n : ℕ}
abbrev Sets (n : ℕ) := Fin n ↪ Finset ℕ

def lookup (a : Sets n) (s : Finset ℕ) : Option (Fin n) :=
  if h : ∃ i, a i = s then some (choose h) else none

theorem lookup_some (a : Sets n) (s : Finset ℕ) (i : Fin n) :
    lookup a s = some i ↔ a i = s := by
  unfold lookup
  split
  · next h =>
    rw [Option.some.injEq,← a.injective.eq_iff,choose_spec h,eq_comm]
  · next h => simp [show a i ≠ s from fun he => h ⟨i,he⟩]

@[simp] theorem lookup_self (a : Sets n) (i : Fin n) : lookup a (a i) = some i :=
  (lookup_some ..).mpr rfl

theorem lookup_none (a : Sets n) (s : Finset ℕ) :
    lookup a s = none ↔ ∀ i, a i ≠ s := by
  unfold lookup
  split <;> simp_all

def lists (a b : Sets n) : Base n := fun j k => lookup a ((b j).erase (atSlot (b j) k))

theorem lookup_basis (a : Sets n) (s : Finset ℕ) (i : Fin n) :
    lift0 (Pi.basisFun ℤ (Fin n)) (lookup a s) i = if a i = s then 1 else 0 := by
  cases h : lookup a s with
  | none =>
    have hn := (lookup_none ..).mp h i
    rw [if_neg hn]; rfl
  | some j =>
    have he := (lookup_some ..).mp h
    simp [lift0,Pi.basisFun_apply,Pi.single_apply,← he,a.injective.eq_iff]

theorem N_entry (a b : Sets n) (hb : ∀ j, (b j).card=d+1) (i j : Fin n) :
    N d (lists a b) i j =
      ∑ v ∈ b j, if a i = (b j).erase v then (-1:ℤ)^rk (b j) v else 0 := by
  let g := fun k => ((-1:ℤ)^k) • lift0 (Pi.basisFun ℤ (Fin n)) (lists a b j k) i
  change (∑ k ∈ Finset.range (d+1), ((-1:ℤ)^k) •
    lift0 (Pi.basisFun ℤ (Fin n)) (lists a b j k)) i = _
  rw [Finset.sum_apply]
  have he := sum_rank (b j) g
  rw [hb] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro v hv
  simp [g,lists,at_rk hv,lookup_basis]

theorem cast_N (K : Type) [Field K] (a b : Sets n) (hb : ∀ j, (b j).card=d+1) :
    (Int.castRingHom K).mapMatrix (N d (lists a b)) = boundaryMinor K a b := by
  ext i j
  change ((N d (lists a b) i j : ℤ) : K) = incCoef K (a i) (b j)
  rw [N_entry a b hb]
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_pow,Int.cast_neg,Int.cast_zero,Int.cast_one]
  unfold incCoef
  rw [← Finset.sum_filter,← Finset.sum_filter]
  have he : (b j).filter (fun v => a i = (b j).erase v) =
      ((b j) \ a i).filter (fun v => insert v (a i) = b j) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hv,h⟩
      rw [h]; exact ⟨⟨hv,Finset.notMem_erase _ _⟩,Finset.insert_erase hv⟩
    · rintro ⟨⟨hv,hn⟩,h⟩
      exact ⟨hv,by rw [← h,Finset.erase_insert hn]⟩
  rw [← he]
  refine Finset.sum_congr rfl ?_
  intro v hv
  rw [(Finset.mem_filter.mp hv).2]
  change (-1:K)^rk (b j) v = (-1:K)^rk ((b j).erase v) v
  rw [erased_ge _ le_rfl]

structure Original (m d : ℕ) (a b : Sets n) : Prop where
  hd : 3 ≤ d
  low : ∀ i, a i ⊆ Finset.range m ∧ (a i).card = d
  mid : ∀ i, b i ⊆ Finset.range m ∧ (b i).card = d+1

namespace Original
variable {a b : Sets n} (D : Original m d a b)
def allowed (m d : ℕ) (b : Sets n) (s : Finset ℕ) :=
  s ⊆ Finset.range m ∧ (s.card ≤ d ∨ ∃ j, b j = s)

def label (I : Type) (d : ℕ) (a b : Sets n) (s : Finset ℕ) : Cell I d n :=
  match lookup b s with
  | some j => Cell.mid (oldF j)
  | none => Cell.E (none,Term.gen (lookup a s))

theorem E_old (i : Fin n) : Cell.E (oldE i) = (Cell.low (oldE i) : Cell I d n) :=
  if_neg (by simp [oldE,e0])

theorem M_old (i : Fin n) : Cell.M (oldF i) = (Cell.mid (oldF i) : Cell I d n) :=
  if_neg (by simp [oldF,f0]; intro h; change Mid.base (.old i) = (Mid.base .nil : Mid d n) at h; cases h)

theorem label_mid (I : Type) (d : ℕ) (a b : Sets n) (j : Fin n) :
    label I d a b (b j) = .mid (oldF j) := by simp [label]

include D

theorem small (s : Finset ℕ) (h : s.card ≤ d) : lookup b s = none := by
  apply (lookup_none ..).mpr
  intro j hj
  have := (D.mid j).2; rw [hj] at this; omega

theorem label_low (I : Type) (i : Fin n) :
    label I d a b (a i) = .low (oldE i) := by
  rw [label,D.small _ (D.low i).2.le,lookup_self]
  exact E_old _

theorem label_small (I : Type) (s : Finset ℕ) (h : s.card < d) :
    label I d a b s = 0 := by
  have h1 : lookup a s = none := by
    apply (lookup_none ..).mpr
    intro i hi
    have := (D.low i).2; rw [hi] at this; omega
  rw [label,D.small _ h.le,h1]
  exact Cell.E0

theorem lab_cases (I : Type) (s : Finset ℕ) :
    label I d a b s = 0 ∨ (∃ i, a i = s ∧ label I d a b s = .low (oldE i)) ∨
      ∃ i, b i = s ∧ label I d a b s = .mid (oldF i) := by
  cases h : lookup b s with
  | some i => exact Or.inr (Or.inr ⟨i,(lookup_some ..).mp h,by simp [label,h]⟩)
  | none =>
    cases h1 : lookup a s with
    | some i =>
      have he := (lookup_some ..).mp h1
      exact Or.inr (Or.inl ⟨i,he,by rw [← he,D.label_low]⟩)
    | none =>
      left
      rw [label,h,h1]
      exact Cell.E0

theorem closed (s : Finset ℕ) (hs : allowed m d b s) (t : Finset ℕ) (ht : t ⊆ s) :
    allowed m d b t := by
  refine ⟨ht.trans hs.1,?_⟩
  by_cases he : t=s
  · rw [he]; exact hs.2
  have h := Finset.card_lt_card (show t ⊂ s from ⟨ht,fun h => he (Finset.Subset.antisymm ht h)⟩)
  rcases hs.2 with h1|⟨i,rfl⟩
  · exact Or.inl (by omega)
  have := (D.mid i).2
  exact Or.inl (by omega)

end Original
end
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn
open Classical Slot
noncomputable section
variable {I : Type} {m d n : ℕ} {a b : Sets n}

namespace Family
variable {B : Base n} (H : Family I d B)

theorem lo_old {e : Low I d n} (h : H.lo e) (h0 : e ≠ e0) (hn : e.1 = none) :
    ∃ j, e = oldE j := by
  rcases h with h | h | ⟨i,x,hx,rfl⟩
  · contradiction
  · exact h
  by_cases hp : x.privateE
  · simp [eName,hp] at hn
  cases x with
  | old j => exact ⟨j,enold _ _⟩
  | nil => exact (h0 (en0 _)).elim
  | _ => exact (hp trivial).elim

theorem mi_old {f : Middle I d n} (h : H.mi f) (h0 : f ≠ f0) (hn : f.1 = none) :
    ∃ j, f = oldF j := by
  rcases h with h | h | ⟨i,x,hx,rfl⟩
  · contradiction
  · exact h
  by_cases hp : x.privateF
  · simp [fName,hp] at hn
  cases x with
  | aux => exact (hp trivial).elim
  | base g =>
    cases g with
    | old j => exact ⟨j,fnold _ _⟩
    | nil => exact (h0 (fn0 _)).elim
    | _ => exact (hp trivial).elim
end Family

namespace Original
variable (D : Original m d a b) (H : Family I d (lists a b))

theorem oldE_ne (j : Fin n) : (oldE j : Low I d n) ≠ e0 := by simp [oldE,e0]
theorem oldF_ne (j : Fin n) : (oldF j : Middle I d n) ≠ f0 := by
  intro h
  have hh := congrArg Prod.snd h
  change Mid.base (.old j) = (Mid.base .nil : Mid d n) at hh
  cases hh

include D in
theorem del (s : Finset ℕ) (hs : allowed m d b s) (v : ℕ) (hv : v ∈ s) :
    label I d a b (s.erase v) = Cell.face H (label I d a b s) (rk s v) := by
  rcases hs.2 with h|⟨j,rfl⟩
  · rw [D.label_small _ _ (by
      have hpos := Finset.card_pos.mpr (show s.Nonempty from ⟨_,hv⟩)
      rw [Finset.card_erase_of_mem hv]; omega)]
    rcases D.lab_cases I s with he|⟨i,_,he⟩|⟨j,hj,_⟩
    · rw [he]; rfl
    · rw [he]; rfl
    have hh := (D.mid j).2
    rw [hj] at hh; omega
  simp only [label_mid,Cell.face,H.pold,lists,at_rk hv]
  have hc := (D.mid j).2
  rw [label,D.small _ (by rw [Finset.card_erase_of_mem hv]; omega)]

def root [Fintype I] : (Cell.table H D.hd).Root m where
  allowed := allowed m d b
  label := label I d a b
  sub _ h := h.1
  down := D.closed
  real s _ := by
    rcases D.lab_cases I s with he|⟨i,rfl,he⟩|⟨i,rfl,he⟩
    · rw [he]; exact ⟨trivial,fun h => (h rfl).elim⟩
    · rw [he]
      exact ⟨⟨Or.inr (Or.inl ⟨_,rfl⟩),oldE_ne _⟩,fun _ => (D.low i).2.symm⟩
    · rw [he]
      exact ⟨⟨Or.inr (Or.inl ⟨_,rfl⟩),oldF_ne _⟩,fun _ => (D.mid i).2.symm⟩
  del := D.del H
  old s _ := by
    rcases D.lab_cases I s with he|⟨i,_,he⟩|⟨i,_,he⟩ <;> rw [he] <;> rfl
  unique s t _ _ hn he := by
    rcases D.lab_cases I s with hs|⟨i,rfl,hs⟩|⟨i,rfl,hs⟩ <;>
      rcases D.lab_cases I t with ht|⟨j,rfl,ht⟩|⟨j,rfl,ht⟩ <;>
        rw [hs,ht] at he <;> try contradiction
    · simp [oldE] at he; rw [he]
    · simp [oldF] at he; rw [he]
  covers c hc hn ho := by
    cases c with
    | nil => exact (hn rfl).elim
    | high => contradiction
    | low e =>
      obtain ⟨i,rfl⟩ := H.lo_old hc.1 hc.2 ho
      exact ⟨a i,⟨(D.low i).1,Or.inl (D.low i).2.le⟩,D.label_low I i⟩
    | mid f =>
      obtain ⟨i,rfl⟩ := H.mi_old hc.1 hc.2 ho
      exact ⟨b i,⟨(D.mid i).1,Or.inr ⟨i,rfl⟩⟩,label_mid ..⟩
end Original
end
end OMA.Aux_S_mo_364725.Horn

namespace OMA.Aux_S_mo_364725.Horn.Table.Root.Place
open Classical Slot
noncomputable section
variable {C I : Type} [Zero C] {T : Table C I} {m M : ℕ} {R : T.Root m}
variable {s t : F M} {c : C} {u v : Fin M} {a b : S}
variable (P : R.Place M)

def old (s : S) := s.image (P.code none)
def U := insert P.apex (P.old (Finset.range m))

theorem old_inj (ha : a ⊆ Finset.range m) (hb : b ⊆ Finset.range m)
    (h : P.old a = P.old b) : a=b := by
  apply Finset.coe_injective
  apply ((P.mono none).injOn.image_eq_image_iff ha hb).mp
  simpa only [old,Finset.coe_image] using congrArg (fun t : F M => (t : Set (Fin M))) h

theorem old_card (ha : a ⊆ Finset.range m) : (P.old a).card = a.card :=
  Finset.card_image_of_injOn ((P.mono none).injOn.mono ha)

theorem old_no (ha : a ⊆ Finset.range m) : P.apex ∉ P.old a := by
  intro h
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
  exact (P.safe none _ (Finset.mem_range.mp (ha hi))).1 he

theorem Ucard : P.U.card = m+1 := by
  rw [U,Finset.card_insert_of_notMem (P.old_no (Finset.Subset.refl _)),
    P.old_card (Finset.Subset.refl _),Finset.card_range]

theorem old_sub (ha : a ⊆ Finset.range m) : P.old a ⊆ P.U :=
  (Finset.image_mono _ ha).trans (Finset.subset_insert ..)

theorem old_block (ha : R.allowed a) :
    P.old a = P.block (c:=R.label a) ⟨none,a,ha,rfl⟩ := by
  unfold block pt
  dsimp
  unfold old
  simpa only [Finset.image_image,Function.comp_def] using
    congrArg (Finset.image (P.code none)) (image_all a).symm

theorem old_mem (ha : R.allowed a) : P.old a ∈ P.X := by
  rw [P.old_block ha]
  exact (P.blockLift _).mem

theorem old_proj (ha : R.allowed a) : P.proj (P.old a) = R.label a := by
  rw [P.old_block ha,block_proj]

theorem old_cone (ha : R.allowed a) (hh : R.label a = 0) : insert P.apex (P.old a) ∈ P.X := by
  rw [P.old_block ha]
  let L := P.blockLift (R:=R) (c:=R.label a) ⟨none,a,ha,rfl⟩
  exact (L.inactive_iff.mpr hh).insert.mem

variable {P}
theorem split_U (hs : s ⊆ P.U) :
    ∃ a : S, a ⊆ Finset.range m ∧ P.old a = s.erase P.apex := by
  have h : s.erase P.apex ⊆ P.old (Finset.range m) := by
    intro v hv
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hs hm)).resolve_left hn
  let a := (Finset.range m).filter (fun i => P.code none i ∈ s.erase P.apex)
  refine ⟨a,Finset.filter_subset ..,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  intro hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (h hv)
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hv⟩,rfl⟩

theorem strip (hs : s ∈ P.X) : ∃ c, Nonempty (P.Lift (s.erase P.apex) c) := by
  rcases mem_X hs with ⟨c,⟨L⟩⟩|h
  · rw [Finset.erase_eq_of_notMem L.no_apex]; exact ⟨c,⟨L⟩⟩
  exact ⟨0,h⟩

theorem extra (hs : s ∈ P.X) : P.v ∉ s ∧ P.w ∉ s := by
  obtain ⟨c,⟨L⟩⟩ := strip hs
  constructor
  · intro h
    exact (L.safe (Finset.mem_erase.mpr ⟨P.av.symm,h⟩)).2.1 rfl
  intro h
  exact (L.safe (Finset.mem_erase.mpr ⟨P.aw.symm,h⟩)).2.2 rfl

theorem outside (hs : s ∈ P.X) (hv : v ∈ s) (hn : v ∉ P.U) :
    ∃ F : T.Flag, P.chart v = some F := by
  obtain ⟨c,⟨L⟩⟩ := strip hs
  have h : v ∈ s.erase P.apex :=
    Finset.mem_erase.mpr ⟨fun he => hn (Finset.mem_insert.mpr (Or.inl he)),hv⟩
  cases he : P.chart v with
  | some F => exact ⟨F,rfl⟩
  | none =>
    have heq := (L.ch h).trans he
    have hh := pt_bound (L.bound h)
    rw [heq] at hh
    exfalso
    apply hn
    apply Finset.mem_insert_of_mem
    have hx := L.actual _ h
    unfold pt at hx
    rw [heq] at hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hh,hx⟩

def arm (P : R.Place M) (p : I → Nat.Primes) (i : Nat.Primes) : CX M :=
  P.X.filter (fun t => ∃ v ∈ t.erase P.apex, ∃ F, P.chart v = some F ∧ p F.color = i)

theorem key (p : I → Nat.Primes) (i : Nat.Primes) (h : s ∈ P.arm p i)
    (hv : v ∈ s.erase P.apex) {F : T.Flag} (he : P.chart v = some F) : p F.color = i := by
  obtain ⟨hs,w,hw,G,hg,hi⟩ := Finset.mem_filter.mp h
  obtain ⟨c,⟨L⟩⟩ := strip hs
  rw [L.same_arm hv hw he hg,hi]

theorem disj (P : R.Place M) (p : I → Nat.Primes) (i j : Nat.Primes) (hn : i ≠ j) :
    Disjoint (P.arm p i) (P.arm p j) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨_,v,hv,F,he,hi⟩ := Finset.mem_filter.mp hs
  exact hn (hi.symm.trans (key p _ ht hv he))

theorem sep (P : R.Place M) (p : I → Nat.Primes) (i : Nat.Primes)
    (s : F M) (hn : ¬s ⊆ P.U) (t : F M) (ht : t ∈ P.arm p i) (hst : s ⊆ t)
    (z : F M) (hz : z ∈ P.X) (hsz : s ⊆ z) : z ∈ P.arm p i := by
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hn
  obtain ⟨F,he⟩ := outside hz (hsz hv) hv'
  have hne : v ≠ P.apex := fun h => hv' (Finset.mem_insert.mpr (Or.inl h))
  exact Finset.mem_filter.mpr ⟨hz,v,Finset.mem_erase.mpr ⟨hne,hsz hv⟩,F,he,
    key p _ ht (Finset.mem_erase.mpr ⟨hne,hst hv⟩) he⟩

theorem belongs (P : R.Place M) (p : I → Nat.Primes) (hs : s ∈ P.X)
    {i : I} (hi : T.arm (P.proj s) = some i) : s ∈ P.arm p (p i) := by
  have hn : P.proj s ≠ 0 := by intro h; simp [h,T.arm0] at hi
  obtain ⟨L⟩ := (proj_spec hn).2.1
  obtain ⟨v,hv⟩ := L.nonempty hn
  have he : v ∈ s.erase P.apex := Finset.mem_erase.mpr ⟨(L.safe hv).1,hv⟩
  cases h : P.chart v with
  | none =>
    have hh := (L.p v).rooted ((L.ch hv).trans h)
    rw [hi] at hh
    contradiction
  | some F =>
    exact Finset.mem_filter.mpr ⟨hs,v,he,F,h,congrArg p (L.private_part hv h hi)⟩

end
end OMA.Aux_S_mo_364725.Horn.Table.Root.Place

namespace OMA.Aux_S_mo_364725.Horn.Original
open Classical Slot Table Table.Root
noncomputable section
variable {I : Type} [Fintype I] {m M d n : ℕ} {a b : Sets n}
variable {D : Original m d a b} {H : Family I d (lists a b)}
variable (P : (D.root H).Place M)

def rows : Fin n ↪ F M where
  toFun i := P.old (a i)
  inj' := fun i j h => a.injective (P.old_inj (D.low i).1 (D.low j).1 h)

theorem rows_ok (i : Fin n) : rows P i ⊆ P.U ∧ (rows P i).card = d ∧ P.apex ∉ rows P i :=
  ⟨P.old_sub (D.low i).1,(P.old_card (D.low i).1).trans (D.low i).2,P.old_no (D.low i).1⟩

theorem apex_mem : {P.apex} ∈ P.X := by
  have hd := D.hd
  have h := P.old_cone (a:=∅) (show allowed m d b ∅ from
    ⟨Finset.empty_subset _,Or.inl (by simp)⟩) (D.label_small I ∅ (by simp; omega))
  simpa [Place.old] using h

theorem covers : P.U.powersetCard d ⊆ P.X := by
  intro s hs
  obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨t,ht,he⟩ := Place.split_U hu
  have hh := P.old_card ht
  rw [he] at hh
  by_cases ha : P.apex ∈ s
  · have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨_,ha⟩)
    rw [Finset.card_erase_of_mem ha] at hh
    have hl : t.card < d := by omega
    have h := P.old_cone (a:=t) (show allowed m d b t from
      ⟨ht,Or.inl hl.le⟩) (D.label_small I t hl)
    rw [he,Finset.insert_erase ha] at h
    exact h
  rw [Finset.erase_eq_of_notMem ha] at hh he
  rw [← he]
  exact P.old_mem (show allowed m d b t from ⟨ht,Or.inl (by omega)⟩)

variable {A : Type} [AddCommGroup A]
def rowFun (r : Fin n → F M) (v : Fin n → A) (s : F M) :=
  ∑ j, if s=r j then v j else 0

theorem val_rowFun (r : Fin n → F M) (v : Fin n → A) (x : Ch M) :
    Co.val (rowFun r v) x = ∑ j, x (r j) • v j := by
  simp only [Co.val,rowFun,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_eq_single (r j)]
  · simp
  · intro t _ ht; simp [ht]
  simp

theorem eval_old (f : Cell I d n → A) (hf : f 0 = 0)
    (v : Fin n → A) (hv : ∀ j, f (.low (oldE j)) = v j)
    (s : F M) (hs : s ∈ P.U.powersetCard d) :
    f (P.proj s) = rowFun (rows P) v s := by
  obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨t,ht,he⟩ := Place.split_U hu
  have hh := P.old_card ht
  rw [he] at hh
  by_cases ha : P.apex ∈ s
  · have h0 : P.Inactive s := by
      rcases Place.mem_X (covers P hs) with ⟨c,⟨L⟩⟩|h
      · exact (L.no_apex ha).elim
      exact h
    rw [h0.proj_zero,hf]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun h : s = rows P j => (rows_ok P j).2.2 (h ▸ ha))
  rw [Finset.erase_eq_of_notMem ha] at he hh
  have heq : t.card = d := hh.symm.trans hc
  have ht' : (D.root H).allowed t := ⟨ht,Or.inl heq.le⟩
  rw [← he,P.old_proj ht']
  change f (label I d a b t) = _
  by_cases ht'' : ∃ j, a j=t
  · obtain ⟨j,rfl⟩ := ht''
    rw [D.label_low,hv]
    change v j = rowFun (rows P) v (rows P j)
    simp [rowFun,(rows P).injective.eq_iff]
  rw [label,D.small _ heq.le,(lookup_none ..).mpr (not_exists.mp ht'')]
  change f (Cell.E e0) = _
  rw [Cell.E0,hf]
  symm
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (fun h => ht'' ⟨j,(P.old_inj ht (D.low j).1 h).symm⟩)

theorem detector (q : Nat.Primes) (hq : ∀ x : A, q.val • x = 0)
    (v : Fin n → A) (hv : Rel d (lists a b) v) :
    ∃ f : Cell I d n → A, f 0 = 0 ∧ (∀ j, f (.low (oldE j)) = v j) ∧
      ∀ s ∈ P.X \ P.arm H.prime q, Co.δ (fun t => f (P.proj t)) s = 0 := by
  obtain ⟨e,he,ho,he'⟩ := H.exclude q hq v hv
  let f := Cell.pack e 0
  have hf : f 0 = 0 := rfl
  refine ⟨f,hf,ho,?_⟩
  intro s hs
  obtain ⟨hx,ha⟩ := Finset.mem_sdiff.mp hs
  rw [Place.δproj f hf hx]
  have hpart (i : I) (hi : Cell.arm (P.proj s) = some i) : H.prime i ≠ q := by
    intro h
    exact ha (h ▸ P.belongs H.prime hx hi)
  have hok : Cell.ok H (P.proj s) := P.proj_ok s
  change alt (Cell.size (P.proj s)) f (Cell.face H (P.proj s)) = 0
  generalize P.proj s = c at *
  cases c with
  | nil | low => simp [Cell.face,alt,hf]
  | high z =>
    have hz : (0 : Middle I d n → A) f0 = 0 := rfl
    simp [f,Cell.face,alt,Cell.pack_M e _ hz]
  | mid y =>
    simp only [Cell.face,Cell.size,alt,f,Cell.pack_E e _ he]
    exact he' _ hok.1 hpart

end
end OMA.Aux_S_mo_364725.Horn.Original

namespace OMA.Aux_S_mo_364725
open OMA.S_mo_364725
namespace Horn.Original
open Classical Slot Table Table.Root
noncomputable section
variable {I : Type} [Fintype I] {m M d n : ℕ} {a b : Sets n}
variable {D : Original m d a b} {H : Family I d (lists a b)}
variable (P : (D.root H).Place M)
local instance zfact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem other (q : Nat.Primes) (x : Ch M) (hx : On (P.X \ P.arm H.prime q) x)
    (hb : On (P.U.powersetCard d) (bd x)) :
    liftRows (rows P) q.val (bd x) ∈
      LinearMap.range (boundaryMinor (ZMod q.val) a b).mulVecLin := by
  let L := LinearMap.range (boundaryMinor (ZMod q.val) a b).mulVecLin
  let G := (Fin n → ZMod q.val) ⧸ L
  let red : Vec n →+ (Fin n → ZMod q.val) := {
    toFun y := fun i => (y i : ZMod q.val)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }
  let φ : Vec n →+ G := L.mkQ.toAddMonoidHom.comp red
  let g := Pi.basisFun ℤ (Fin n)
  let v := fun i => φ (g i)
  have hq (z : G) : q.val • z = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (R:=ZMod q.val),ZMod.natCast_self,zero_smul]
  have hv : Rel d (lists a b) v := by
    intro j
    refine (Ncol d _ φ j).trans ?_
    let y := (N d (lists a b)).mulVecLin (g j)
    change L.mkQ (red y) = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    refine ⟨Pi.single j 1,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,← cast_N _ a b (fun i => (D.mid i).2)]
    have he : y = (N d (lists a b)).col j := by
      simp [y,g]
    rw [he]; rfl
  obtain ⟨f,hf,ho,hc⟩ := detector P q hq v hv
  have hzero := Co.val_zero hc hx
  rw [← Co.val_bd,Co.val_of_on (eval_old P f hf v ho) hb,val_rowFun] at hzero
  have he : ∑ j, bd x (rows P j) • v j = L.mkQ (liftRows (rows P) q.val (bd x)) := by
    let y : Vec n := fun i => bd x (rows P i)
    change ∑ j, y j • φ (g j) = φ y
    have hs : ∑ i, y i • g i = y := g.sum_repr y
    simp_rw [← map_zsmul]
    rw [← map_sum,hs]
  rw [he] at hzero
  have hh := LinearMap.mem_ker.mpr hzero
  rw [Submodule.ker_mkQ] at hh
  exact hh

def attached (primes : Finset Nat.Primes) (hm : d+3 ≤ M) : Attached primes m d a b where
  M := M
  hm := hm
  X := P.X
  hx := P.X_closed
  he := P.exactX
  u := P.apex
  v := P.v
  w := P.w
  hu := apex_mem P
  hv _ h := (Place.extra h).1
  hw _ h := (Place.extra h).2
  hne := P.sig
  U := P.U
  hU := P.Ucard
  apex := P.apex
  ha := Finset.mem_insert_self ..
  hsub := covers P
  rows := rows P
  hrows := rows_ok P
  A i := P.arm H.prime i.val
  disj _ _ hij := P.disj H.prime _ _ (fun h => hij (Subtype.ext h))
  sep i s _ := P.sep H.prime i.val s
  other i x hx _ hb := other P i.val x hx hb

end
end Horn.Original

open Horn
theorem attachment : AttachmentLemma := by
  intro primes m d n a b hd ha hb hr
  have hN : (N d (lists a b)).det ≠ 0 := det_of_rank _ (by
    rw [cast_N _ a b (fun i => (hb i).2)]
    exact hr)
  obtain ⟨I,hI,⟨H⟩⟩ := family hd hN
  let D : Original m d a b := ⟨hd,ha,hb⟩
  obtain ⟨M,hM,⟨P⟩⟩ := Table.Root.place_exists (D.root H) d
  exact ⟨Original.attached P primes hM⟩

theorem refuted : ¬ MO := conditional_disproof attachment
end OMA.Aux_S_mo_364725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364725.main) :=
  OMA.Aux_S_mo_364725.refuted
