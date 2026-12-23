import OMAStatements.S_arxiv_2106_07776
import Mathlib

open OMA.S_arxiv_2106_07776
open WreathTreeMixed WreathTowerDoubleCosets WreathPartialLabels WreathTowerMixedQuotient
open MackeyDiagrams
open scoped BigOperators

namespace TreeProof

abbrev z := WreathCubic.z

abbrev co {H : Type*} [Group H] := @WreathDoubleCoset.coords H _


lemma z_ne : z ≠ (1 : WreathCubic.C2) := by decide

lemma zz : z * z = (1 : WreathCubic.C2) := by decide

lemma c2_cases (e : WreathCubic.C2) : e = 1 ∨ e = z := by
  change Multiplicative.toAdd e = (0 : ZMod 2) ∨ Multiplicative.toAdd e = 1
  generalize Multiplicative.toAdd e = x
  fin_cases x <;> first | left; rfl | right; rfl

section
variable {H : Type*} [Group H]

@[simp] lemma co_one : co (1 : H) 1 1 = 1 := by
  apply RegularWreathProduct.ext
  · funext i
    simp [WreathDoubleCoset.coords]
  · rfl

lemma co_eq {a b c d : H} {e f : WreathCubic.C2} :
    co a b e = co c d f ↔ a = c ∧ b = d ∧ e = f := by
  constructor
  · intro h
    exact ⟨by simpa [WreathDoubleCoset.coords] using congrArg (fun w : WreathCubic.W H => w.left 1) h,
      by simpa [WreathDoubleCoset.coords,z_ne] using congrArg (fun w : WreathCubic.W H => w.left z) h,
      congrArg RegularWreathProduct.right h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

lemma co_all (x : WreathCubic.W H) : co (x.left 1) (x.left z) x.right = x := by
  apply RegularWreathProduct.ext
  · funext i
    rcases c2_cases i with rfl | rfl <;> simp [WreathDoubleCoset.coords,z_ne]
  · rfl

@[simp] lemma co_mul_one (a b c d : H) (e : WreathCubic.C2) :
    co a b 1 * co c d e = co (a*c) (b*d) e := by
  apply RegularWreathProduct.ext
  · funext i
    simp [RegularWreathProduct.mul_left, WreathDoubleCoset.coords]
    split <;> simp_all
  · change 1 * e = e
    simp

@[simp] lemma co_mul_z (a b c d : H) (e : WreathCubic.C2) :
    co a b z * co c d e = co (a*d) (b*c) (z*e) := by
  have zi : z⁻¹ = z := inv_eq_of_mul_eq_one_right zz
  apply RegularWreathProduct.ext
  · funext i
    rcases c2_cases i with rfl | rfl <;>
      simp [RegularWreathProduct.mul_left, WreathDoubleCoset.coords, z_ne, zi, zz]
  · rfl

@[simp] lemma left_co (n : Nat) (a : A n) : leftHom n a = co a 1 1 := rfl

lemma incl_inj (p d : Nat) : Function.Injective (includeByGap p d) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro x y h
    change co (includeByGap p d x) 1 1 = co (includeByGap p d y) 1 1 at h
    exact ih (co_eq.mp h).1

lemma incl_at (p d : Nat) (a : A p) :
    towerInclusion (show p ≤ p+d by omega) a = includeByGap p d a := by
  have aux (k : Nat) (e : k=d) (h : p+k=p+d) :
      (cast (congrArg (fun n => A p →* A n) h) (includeByGap p k)) a =
      includeByGap p d a := by
    subst k
    rfl
  exact aux (p+d-p) (by omega) (by omega)

end


lemma zero_eq (x y : A 0) : x = y := by
  change PUnit at x y
  cases x
  cases y
  rfl

lemma incl_refl (p : Nat) (a : A p) : towerInclusion (Nat.le_refl p) a = a := by
  exact incl_at p 0 a

@[simp] lemma incl_succ {p n : Nat} (h : p ≤ n) (a : A p) :
    towerInclusion (show p≤n+1 by omega) a = co (towerInclusion h a) 1 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [incl_at p d, incl_at p (d+1)]
  rfl

lemma tower_inj {p n : Nat} (h : p ≤ n) : Function.Injective (towerInclusion h) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  intro x y he
  rw [incl_at p d, incl_at p d] at he
  exact incl_inj p d he

lemma incl_comp {p t n : Nat} (h : p≤t) (k : t≤n) (a : A p) :
    towerInclusion k (towerInclusion h a) = towerInclusion (h.trans k) a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le k
  induction d with
  | zero => rw [incl_refl]
  | succ d ih =>
    rw [incl_succ (n := t+d) (by omega), incl_succ (n := t+d) (by omega), ih]

lemma left_at (p d : Nat) (l : CosetLabels p d) :
    leftRep p (p+d) (by omega)
      (cast (congrArg (CosetLabels p) (show d=p+d-p by omega)) l) =
      recursiveCosetRep p d l := by
  have aux (k : Nat) (e : d=k) (h : p+k=p+d) :
      cast (congrArg A h) (recursiveCosetRep p k (cast (congrArg (CosetLabels p) e) l)) =
        recursiveCosetRep p d l := by
    subst k
    rfl
  exact aux _ (by omega) (by omega)

lemma cos_gap (p d : Nat) :
    Function.Bijective (fun x : A p × CosetLabels p d =>
      includeByGap p d x.1 * recursiveCosetRep p d x.2) := by
  induction d with
  | zero =>
    constructor
    · rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h
      congr 1
      simpa [includeByGap, recursiveCosetRep] using h
    · intro a
      exact ⟨(a,PUnit.unit),by simp [includeByGap,recursiveCosetRep]⟩
  | succ d ih =>
    constructor
    · rintro ⟨a,l,b,e⟩ ⟨a',l',b',e'⟩ h
      change co (includeByGap p d a) 1 1 * co (recursiveCosetRep p d l) b e =
        co (includeByGap p d a') 1 1 * co (recursiveCosetRep p d l') b' e' at h
      simp only [co_mul_one,one_mul,co_eq] at h
      obtain ⟨h,rfl,rfl⟩ := h
      have hh := ih.1 (a₁ := (a,l)) (a₂ := (a',l')) h
      cases hh
      rfl
    · intro x
      obtain ⟨⟨a,l⟩,h⟩ := ih.2 (x.left 1)
      refine ⟨(a,l,x.left z,x.right),?_⟩
      change co (includeByGap p d a) 1 1 * co (recursiveCosetRep p d l) (x.left z) x.right = x
      change includeByGap p d a * recursiveCosetRep p d l = x.left 1 at h
      simpa only [co_mul_one,one_mul,h] using co_all x

lemma cos_left {p n : Nat} (h : p≤n) :
    Function.Bijective (fun x : A p × CosetLabels p (n-p) =>
      towerInclusion h x.1 * leftRep p n h x.2) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  let e : CosetLabels p d ≃ CosetLabels p (p+d-p) := Equiv.cast (congrArg (CosetLabels p) (by omega))
  let f := Equiv.prodCongr (Equiv.refl (A p)) e
  have he (x : A p × CosetLabels p d) :
      (fun x : A p × CosetLabels p (p+d-p) => towerInclusion h x.1 * leftRep p (p+d) h x.2) (f x) =
        includeByGap p d x.1 * recursiveCosetRep p d x.2 := by
    change towerInclusion h x.1 * leftRep p (p+d) h (e x.2) = _
    rw [incl_at]
    congr 1
    exact left_at p d x.2
  constructor
  · intro x y hxy
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y] at hxy
    rw [he,he] at hxy
    exact f.symm.injective ((cos_gap p d).1 hxy)
  · intro x
    obtain ⟨y,hy⟩ := (cos_gap p d).2 x
    exact ⟨f y,(he y).trans hy⟩

lemma cos_right {p n : Nat} (h : p≤n) :
    Function.Bijective (fun x : A p × CosetLabels p (n-p) =>
      rightRep p n h x.2 * towerInclusion h x.1) := by
  let e := Equiv.prodCongr (Equiv.inv (A p)) (Equiv.refl (CosetLabels p (n-p)))
  have he (x : A p × CosetLabels p (n-p)) :
      ((fun y : A p × CosetLabels p (n-p) => towerInclusion h y.1 * leftRep p n h y.2) (e x))⁻¹ =
        rightRep p n h x.2 * towerInclusion h x.1 := by
    simp [e,rightRep]
  have hb := (Equiv.inv (A n)).bijective.comp ((cos_left h).comp e.bijective)
  simpa only [Function.comp_def, Equiv.inv_apply, he] using hb


structure Reps {X : Type*} {L : Type*} (R : X → X → Prop) (r : L → X) : Prop where
  cover : ∀ x, ∃ l, R (r l) x
  unique : ∀ {i j}, R (r i) (r j) → i = j

lemma sym_out {X : Type*} (l : Sym2 X) : s(l.out.1,l.out.2) = l := Quot.out_eq l

lemma base_conj (n : Nat) :
    Reps (fun x y : A n => ∃ a : A n, a*x = y*a) (baseConjRep n) := by
  induction n with
  | zero =>
    exact ⟨fun x => ⟨PUnit.unit,1,zero_eq _ _⟩, fun {i j} _ => by cases i; cases j; rfl⟩
  | succ n ih =>
    constructor
    · intro w
      rw [← co_all w]
      rcases c2_cases w.right with he | he
      · rw [he]
        obtain ⟨i,u,hu⟩ := ih.cover (w.left 1)
        obtain ⟨j,v,hv⟩ := ih.cover (w.left z)
        let l : Sym2 (ConjLabels n) := s(i,j)
        refine ⟨Sum.inl l,?_⟩
        have h : (l.out.1,l.out.2) = (i,j) ∨ (l.out.1,l.out.2) = (j,i) :=
          Sym2.mk_eq_mk_iff.mp (sym_out l)
        rcases h with h | h
        · refine ⟨co u v 1,?_⟩
          change co u v 1 * co (baseConjRep n l.out.1) (baseConjRep n l.out.2) 1 =
            co (w.left 1) (w.left z) 1 * co u v 1
          simp only [co_mul_one,co_eq,one_mul]
          have h₁ : l.out.1 = i := congrArg Prod.fst h
          have h₂ : l.out.2 = j := congrArg Prod.snd h
          rw [h₁,h₂]
          exact ⟨hu,hv,True.intro⟩
        · refine ⟨co u v z,?_⟩
          change co u v z * co (baseConjRep n l.out.1) (baseConjRep n l.out.2) 1 =
            co (w.left 1) (w.left z) 1 * co u v z
          simp only [co_mul_one,co_mul_z,co_eq,mul_one,one_mul]
          have h₁ : l.out.1 = j := congrArg Prod.fst h
          have h₂ : l.out.2 = i := congrArg Prod.snd h
          rw [h₁,h₂]
          exact ⟨hu,hv,True.intro⟩
      · rw [he]
        obtain ⟨i,u,hu⟩ := ih.cover (w.left 1 * w.left z)
        refine ⟨Sum.inr i,co u (w.left z * u) 1,?_⟩
        change co u (w.left z * u) 1 * co (baseConjRep n i) 1 z =
          co (w.left 1) (w.left z) z * co u (w.left z * u) 1
        simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one]
        exact ⟨hu.trans (mul_assoc _ _ _),True.intro,True.intro⟩
    · rintro (i|i) (j|j) ⟨w,hw⟩
      all_goals
        rw [← co_all w] at hw
        rcases c2_cases w.right with he | he
      · rw [he] at hw
        change co (w.left 1) (w.left z) 1 * co (baseConjRep n i.out.1) (baseConjRep n i.out.2) 1 =
          co (baseConjRep n j.out.1) (baseConjRep n j.out.2) 1 * co (w.left 1) (w.left z) 1 at hw
        simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one,zz] at hw
        obtain ⟨h₁,h₂,_⟩ := hw
        apply congrArg Sum.inl
        rw [← sym_out i, ← sym_out j]
        exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext (ih.unique ⟨_,h₁⟩) (ih.unique ⟨_,h₂⟩)))
      · rw [he] at hw
        change co (w.left 1) (w.left z) z * co (baseConjRep n i.out.1) (baseConjRep n i.out.2) 1 =
          co (baseConjRep n j.out.1) (baseConjRep n j.out.2) 1 * co (w.left 1) (w.left z) z at hw
        simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one] at hw
        obtain ⟨h₁,h₂,_⟩ := hw
        apply congrArg Sum.inl
        rw [← sym_out i, ← sym_out j]
        exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext (ih.unique ⟨_,h₂⟩) (ih.unique ⟨_,h₁⟩)))
      · rw [he] at hw
        change co (w.left 1) (w.left z) 1 * co (baseConjRep n i.out.1) (baseConjRep n i.out.2) 1 =
          co (baseConjRep n j) 1 z * co (w.left 1) (w.left z) 1 at hw
        simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one] at hw
        exact (z_ne hw.2.2.symm).elim
      · rw [he] at hw
        change co (w.left 1) (w.left z) z * co (baseConjRep n i.out.1) (baseConjRep n i.out.2) 1 =
          co (baseConjRep n j) 1 z * co (w.left 1) (w.left z) z at hw
        simp only [co_mul_z,co_eq,one_mul,mul_one,zz] at hw
        exact (z_ne hw.2.2).elim
      · rw [he] at hw
        change co (w.left 1) (w.left z) 1 * co (baseConjRep n i) 1 z =
          co (baseConjRep n j.out.1) (baseConjRep n j.out.2) 1 * co (w.left 1) (w.left z) 1 at hw
        simp only [co_mul_one,co_eq,mul_one] at hw
        exact (z_ne hw.2.2).elim
      · rw [he] at hw
        change co (w.left 1) (w.left z) z * co (baseConjRep n i) 1 z =
          co (baseConjRep n j.out.1) (baseConjRep n j.out.2) 1 * co (w.left 1) (w.left z) z at hw
        simp only [co_mul_one,co_mul_z,co_eq,mul_one,zz] at hw
        exact (z_ne hw.2.2.symm).elim
      · rw [he] at hw
        change co (w.left 1) (w.left z) 1 * co (baseConjRep n i) 1 z =
          co (baseConjRep n j) 1 z * co (w.left 1) (w.left z) 1 at hw
        simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one] at hw
        obtain ⟨h₁,h₂,_⟩ := hw
        exact congrArg Sum.inr (ih.unique ⟨_,by rwa [← h₂] at h₁⟩)
      · rw [he] at hw
        change co (w.left 1) (w.left z) z * co (baseConjRep n i) 1 z =
          co (baseConjRep n j) 1 z * co (w.left 1) (w.left z) z at hw
        simp only [co_mul_z,co_eq,one_mul,mul_one,zz] at hw
        obtain ⟨h₁,h₂,_⟩ := hw
        exact congrArg Sum.inr (ih.unique ⟨_,by rwa [h₁] at h₂⟩)

lemma partial_gap (s d : Nat) :
    Reps (fun x y : A (s+d) => ∃ a : A s, includeByGap s d a*x = y*includeByGap s d a)
      (partialRep s d) := by
  induction d with
  | zero => exact base_conj s
  | succ d ih =>
    constructor
    · intro w
      rw [← co_all w]
      rcases c2_cases w.right with he | he
      · rw [he]
        obtain ⟨l,a,ha⟩ := ih.cover (w.left 1)
        refine ⟨Sum.inl (l,w.left z),a,?_⟩
        change co (includeByGap s d a) 1 1 * co (partialRep s d l) (w.left z) 1 =
          co (w.left 1) (w.left z) 1 * co (includeByGap s d a) 1 1
        simp [ha]
      · rw [he]
        obtain ⟨⟨a,l⟩,ha⟩ := (cos_gap s d).2 (w.left 1)
        refine ⟨Sum.inr (l,w.left z * includeByGap s d a),a,?_⟩
        change co (includeByGap s d a) 1 1 * co (recursiveCosetRep s d l)
          (w.left z * includeByGap s d a) z = co (w.left 1) (w.left z) z * co (includeByGap s d a) 1 1
        simpa [co_eq] using ha
    · rintro (⟨i,b⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,c⟩) ⟨a,ha⟩
      · change co (includeByGap s d a) 1 1 * co (partialRep s d i) b 1 =
          co (partialRep s d j) c 1 * co (includeByGap s d a) 1 1 at ha
        simp only [co_mul_one,co_eq,one_mul,mul_one,and_true] at ha
        rw [ih.unique ⟨a,ha.1⟩,ha.2]
      · have h := congrArg RegularWreathProduct.right ha
        change (1 : WreathCubic.C2) * 1 = z * 1 at h
        exact (z_ne (by simpa using h.symm)).elim
      · have h := congrArg RegularWreathProduct.right ha
        change (1 : WreathCubic.C2) * z = 1 * 1 at h
        exact (z_ne (by simpa using h)).elim
      · change co (includeByGap s d a) 1 1 * co (recursiveCosetRep s d i) b z =
          co (recursiveCosetRep s d j) c z * co (includeByGap s d a) 1 1 at ha
        simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one,and_true] at ha
        have h := (cos_gap s d).1 (a₁ := (a,i)) (a₂ := (1,j)) (by simpa using ha.1)
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        simp_all <;> rfl

lemma partial_at {s m : Nat} (h : s ≤ m) :
    Reps (fun x y : A m => ∃ a : A s, towerInclusion h a*x = y*towerInclusion h a)
      (partialRepAt s m h) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have aux (k : Nat) (e : k=d) (hk : s+k=s+d) (l : PartialConjLabels s k) :
      partialRepAtGap s k (s+d) hk l = partialRep s d (cast (congrArg (PartialConjLabels s) e) l) := by
    subst k
    rfl
  let e : PartialConjLabels s (s+d-s) ≃ PartialConjLabels s d :=
    Equiv.cast (congrArg (PartialConjLabels s) (by omega))
  have hr (l : PartialConjLabels s (s+d-s)) :
      partialRepAt s (s+d) h l = partialRep s d (e l) := aux _ (by omega) _ l
  constructor
  · intro x
    obtain ⟨l,a,ha⟩ := (partial_gap s d).cover x
    exact ⟨e.symm l,a,by simpa only [hr,e.apply_symm_apply,incl_at] using ha⟩
  · rintro i j ⟨a,ha⟩
    apply e.injective
    exact (partial_gap s d).unique ⟨a,by simpa only [hr,incl_at] using ha⟩


lemma incl_cast {s p n : Nat} (e : s=p) (h : p ≤ n) (x : A s) :
    towerInclusion h (cast (congrArg A e) x) = towerInclusion (e ▸ h) x := by
  cases e
  rfl

lemma common {p q n : Nat} (hp : p ≤ n) (hq : q ≤ n) (a : A p) (b : A q) :
    towerInclusion hq b = towerInclusion hp a ↔
      ∃ v : A (min p q), a = towerInclusion (Nat.min_le_left p q) v ∧
        b = towerInclusion (Nat.min_le_right p q) v := by
  constructor
  · intro h
    rcases le_total p q with hpq | hqp
    · let v : A (min p q) := cast (congrArg A (min_eq_left hpq).symm) a
      have ha : towerInclusion (Nat.min_le_left p q) v = a := by
        dsimp [v]
        rw [incl_cast (min_eq_left hpq).symm, incl_refl]
      refine ⟨v,ha.symm,tower_inj hq ?_⟩
      rw [h, incl_comp, ← incl_comp (Nat.min_le_left p q) hp,ha]
    · let v : A (min p q) := cast (congrArg A (min_eq_right hqp).symm) b
      have hb : towerInclusion (Nat.min_le_right p q) v = b := by
        dsimp [v]
        rw [incl_cast (min_eq_right hqp).symm, incl_refl]
      refine ⟨v,tower_inj hp ?_,hb.symm⟩
      rw [← h, incl_comp, ← incl_comp (Nat.min_le_right p q) hq,hb]
  · rintro ⟨v,rfl,rfl⟩
    rw [incl_comp,incl_comp]

abbrev DLabels (p q d : Nat) := OverlapLabels (max p q) d ⊕ DisjointLabels p q d

def residual {p q d : Nat} (i : DLabels p q d) (a : A p) (b : A q) : Prop :=
  match i with
  | Sum.inl _ => ∃ v : A (min p q), a = towerInclusion (Nat.min_le_left p q) v ∧
        b = towerInclusion (Nat.min_le_right p q) v
  | Sum.inr _ => a = 1 ∧ b = 1

lemma double_cover (p q d : Nat) :
    ∀ x : A (max p q+d), ∃ (i : DLabels p q d) (a : A p) (b : A q),
      towerInclusion (by omega : q ≤ max p q+d) b * doubleRep p q d i =
        x * towerInclusion (by omega : p ≤ max p q+d) a := by
  induction d with
  | zero =>
    intro x
    rcases le_total p q with h | h
    · have hq : max p q = q := max_eq_right h
      refine ⟨Sum.inl PUnit.unit,1,cast (congrArg A hq) x,?_⟩
      change towerInclusion _ (cast (congrArg A hq) x) * 1 = x * towerInclusion _ 1
      rw [map_one,mul_one,mul_one,incl_cast hq,incl_refl]
    · have hp : max p q = p := max_eq_left h
      refine ⟨Sum.inl PUnit.unit,cast (congrArg A hp) x⁻¹,1,?_⟩
      change towerInclusion _ 1 * 1 = x * towerInclusion _ (cast (congrArg A hp) x⁻¹)
      rw [map_one,one_mul,incl_cast hp,incl_refl,mul_inv_cancel]
  | succ d ih =>
    intro x
    change WreathCubic.W (A (max p q+d)) at x
    rw [← co_all x]
    rcases c2_cases x.right with he | he
    · rw [he]
      obtain ⟨i,a,b,h⟩ := ih (x.left 1)
      cases i with
      | inl i =>
        refine ⟨Sum.inl (i,x.left z),a,b,?_⟩
        rw [incl_succ (n := max p q+d) (by omega), incl_succ (n := max p q+d) (by omega)]
        change co _ 1 1 * co (doubleRep p q d (Sum.inl i)) (x.left z) 1 =
          co (x.left 1) (x.left z) 1 * co _ 1 1
        refine (co_mul_one _ _ _ _ _).trans (Eq.trans ?_ (co_mul_one _ _ _ _ _).symm)
        exact co_eq.mpr ⟨h,by simp,rfl⟩
      | inr i =>
        refine ⟨Sum.inr (Sum.inl (i,x.left z)),a,b,?_⟩
        rw [incl_succ (n := max p q+d) (by omega), incl_succ (n := max p q+d) (by omega)]
        change co _ 1 1 * co (doubleRep p q d (Sum.inr i)) (x.left z) 1 =
          co (x.left 1) (x.left z) 1 * co _ 1 1
        refine (co_mul_one _ _ _ _ _).trans (Eq.trans ?_ (co_mul_one _ _ _ _ _).symm)
        exact co_eq.mpr ⟨h,by simp,rfl⟩
    · rw [he]
      obtain ⟨⟨b,i⟩,hb⟩ := (cos_left (by omega : q ≤ max p q+d)).2 (x.left 1)
      obtain ⟨⟨a,j⟩,ha⟩ := (cos_right (by omega : p ≤ max p q+d)).2 (x.left z)
      refine ⟨Sum.inr (Sum.inr (i,j)),a⁻¹,b,?_⟩
      rw [incl_succ (n := max p q+d) (by omega), incl_succ (n := max p q+d) (by omega)]
      change co _ 1 1 * co (leftRep q _ _ i) (rightRep p _ _ j) z =
        co (x.left 1) (x.left z) z * co _ 1 1
      change rightRep p _ _ j * towerInclusion _ a = x.left z at ha
      change towerInclusion _ b * leftRep q _ _ i = x.left 1 at hb
      refine (co_mul_one _ _ _ _ _).trans (Eq.trans ?_ (co_mul_z _ _ _ _ _).symm)
      apply co_eq.mpr
      refine ⟨hb.trans (mul_one _).symm,?_ ,(mul_one _).symm⟩
      rw [one_mul,map_inv,← ha,mul_inv_cancel_right]

lemma double_exact (p q d : Nat) :
    ∀ (i j : DLabels p q d) (a : A p) (b : A q),
      towerInclusion (by omega : q ≤ max p q+d) b * doubleRep p q d i =
        doubleRep p q d j * towerInclusion (by omega : p ≤ max p q+d) a ↔
      i = j ∧ residual i a b := by
  induction d with
  | zero =>
    rintro (i|i) (j|j) a b
    · cases i
      cases j
      change towerInclusion _ b * 1 = 1 * towerInclusion _ a ↔ _
      rw [mul_one,one_mul,common (n := max p q)]
      constructor
      · intro h
        exact ⟨rfl,h⟩
      · exact And.right
    · exact j.elim
    · exact i.elim
    · exact i.elim
  | succ d ih =>
    intro i j a b
    rcases i with ⟨i,u⟩ | (⟨i,u⟩ | ⟨i,u⟩) <;>
      rcases j with ⟨j,v⟩ | (⟨j,v⟩ | ⟨j,v⟩)
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (doubleRep p q d (Sum.inl i)) u 1 =
        co (doubleRep p q d (Sum.inl j)) v 1 * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_eq,one_mul,mul_one,and_true]
      rw [ih (Sum.inl i) (Sum.inl j) a b]
      change ((Sum.inl i : DLabels p q d) = Sum.inl j ∧ _) ∧ u = v ↔
        (Sum.inl (i,u) : (OverlapLabels (max p q) d × A (max p q+d)) ⊕ DisjointLabels p q (d+1)) =
          Sum.inl (j,v) ∧ _
      simp only [residual,Sum.inl.injEq,Prod.mk.injEq]
      tauto
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (doubleRep p q d (Sum.inl i)) u 1 =
        co (doubleRep p q d (Sum.inr j)) v 1 * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_eq,one_mul,mul_one,and_true]
      constructor
      · intro h
        have hh := (ih (Sum.inl i) (Sum.inr j) a b).mp h.1
        cases hh.1
      · intro h
        cases h.1
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (doubleRep p q d (Sum.inl i)) u 1 =
        co (leftRep q _ _ j) (rightRep p _ _ v) z * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one]
      constructor
      · simp [Ne.symm z_ne]
      · intro h
        have h' := h.1
        nomatch h'
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (doubleRep p q d (Sum.inr i)) u 1 =
        co (doubleRep p q d (Sum.inl j)) v 1 * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_eq,one_mul,mul_one,and_true]
      constructor
      · intro h
        have hh := (ih (Sum.inr i) (Sum.inl j) a b).mp h.1
        cases hh.1
      · intro h
        cases h.1
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (doubleRep p q d (Sum.inr i)) u 1 =
        co (doubleRep p q d (Sum.inr j)) v 1 * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_eq,one_mul,mul_one,and_true]
      rw [ih (Sum.inr i) (Sum.inr j) a b]
      change ((Sum.inr i : DLabels p q d) = Sum.inr j ∧ _) ∧ u = v ↔
        (Sum.inr (Sum.inl (i,u)) : OverlapLabels (max p q) (d+1) ⊕
          ((DisjointLabels p q d × A (max p q+d)) ⊕
          (CosetLabels q (max p q+d-q) × CosetLabels p (max p q+d-p)))) =
          Sum.inr (Sum.inl (j,v)) ∧ _
      simp only [residual,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq]
      tauto
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (doubleRep p q d (Sum.inr i)) u 1 =
        co (leftRep q _ _ j) (rightRep p _ _ v) z * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one]
      constructor
      · simp [Ne.symm z_ne]
      · intro h
        have h' := h.1
        nomatch h'
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (leftRep q _ _ i) (rightRep p _ _ u) z =
        co (doubleRep p q d (Sum.inl j)) v 1 * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_eq,one_mul,mul_one]
      constructor
      · simp [z_ne]
      · intro h
        have h' := h.1
        nomatch h'
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (leftRep q _ _ i) (rightRep p _ _ u) z =
        co (doubleRep p q d (Sum.inr j)) v 1 * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_eq,one_mul,mul_one]
      constructor
      · simp [z_ne]
      · intro h
        have h' := h.1
        nomatch h'
    · rw [incl_succ (p := q) (n := max p q+d) (by omega),
        incl_succ (p := p) (n := max p q+d) (by omega)]
      change co (towerInclusion (by omega : q ≤ max p q+d) b) 1 1 * co (leftRep q _ _ i) (rightRep p _ _ u) z =
        co (leftRep q _ _ j) (rightRep p _ _ v) z * co (towerInclusion (by omega : p ≤ max p q+d) a) 1 1 ↔ _
      simp only [co_mul_one,co_mul_z,co_eq,one_mul,mul_one,and_true]
      constructor
      · rintro ⟨h₁,h₂⟩
        have h₃ := (cos_left (by omega : q ≤ max p q+d)).1
          (a₁ := (b,i)) (a₂ := (1,j)) (by simpa using h₁)
        have h₄ := (cos_right (by omega : p ≤ max p q+d)).1
          (a₁ := (1,u)) (a₂ := (a,v)) (by simpa using h₂)
        cases h₃
        cases h₄
        exact ⟨rfl,rfl,rfl⟩
      · rintro ⟨h,ha,hb⟩
        cases h
        rw [ha,hb]
        simp


lemma double_transfer (p q d k : Nat) (e : k=d) (hn : max p q+k=max p q+d)
    (i : DLabels p q k) :
    doubleRepAtGap p q k (max p q+d) hn i =
      doubleRep p q d (cast (congrArg (DLabels p q) e) i) := by
  subst k
  rfl

lemma residual_cast {p q d k : Nat} (e : k=d) (i : DLabels p q k) (a : A p) (b : A q) :
    residual (cast (congrArg (DLabels p q) e) i) a b ↔ residual i a b := by
  subst k
  rfl

lemma double_cover_at {p q n : Nat} (hp : p ≤ n) (hq : q ≤ n) (x : A n) :
    ∃ (i : DLabels p q (n-max p q)) (a : A p) (b : A q),
      towerInclusion hq b * doubleRepAtGap p q _ n (by omega) i = x * towerInclusion hp a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show max p q ≤ n by omega)
  let e : DLabels p q (max p q+d-max p q) ≃ DLabels p q d :=
    Equiv.cast (congrArg (DLabels p q) (by omega))
  obtain ⟨i,a,b,h⟩ := double_cover p q d x
  refine ⟨e.symm i,a,b,?_⟩
  have he : doubleRepAtGap p q _ (max p q+d) (by omega) (e.symm i) =
      doubleRep p q d (e (e.symm i)) := double_transfer p q d _ (by omega) _ _
  rw [he,e.apply_symm_apply]
  exact h

lemma double_exact_at {p q n : Nat} (hp : p ≤ n) (hq : q ≤ n)
    (i j : DLabels p q (n-max p q)) (a : A p) (b : A q) :
    towerInclusion hq b * doubleRepAtGap p q _ n (by omega) i =
      doubleRepAtGap p q _ n (by omega) j * towerInclusion hp a ↔ i = j ∧ residual i a b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show max p q ≤ n by omega)
  let e : DLabels p q (max p q+d-max p q) ≃ DLabels p q d :=
    Equiv.cast (congrArg (DLabels p q) (by omega))
  have he (l : DLabels p q (max p q+d-max p q)) :
      doubleRepAtGap p q _ (max p q+d) (by omega) l =
      doubleRep p q d (e l) := double_transfer p q d _ (by omega) _ _
  rw [he,he,double_exact]
  exact and_congr e.injective.eq_iff (residual_cast (by omega) i a b)

def MixRel {m n p q : Nat} (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n)
    (x y : A m × A n) : Prop :=
  ∃ (a : A p) (b : A q), towerInclusion hpm a * x.1 = y.1 * towerInclusion hqm b ∧
    towerInclusion hqn b * x.2 = y.2 * towerInclusion hpn a

lemma mixed_reps {m n p q : Nat} (hpm : p ≤ m) (hpn : p ≤ n)
    (hqm : q ≤ m) (hqn : q ≤ n) :
    Reps (MixRel hpm hpn hqm hqn) (mixedRepresentative m n p q hpm hpn hqm hqn) := by
  let dr (i : DLabels p q (n-max p q)) := doubleRepAtGap p q _ n (by omega) i
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨i,a,b,h⟩ := double_cover_at hpn hqn y
    let x' := (towerInclusion hpm a)⁻¹ * x * towerInclusion hqm b
    have hx : towerInclusion hpm a * x' = x * towerInclusion hqm b := by
      simp [x', ← mul_assoc]
    cases i with
    | inr i =>
      exact ⟨Sum.inr (i,x'),a,b,hx,h⟩
    | inl i =>
      obtain ⟨l,v,hv⟩ := (partial_at (show min p q ≤ m by omega)).cover x'
      let ap := towerInclusion (Nat.min_le_left p q) v
      let bq := towerInclusion (Nat.min_le_right p q) v
      have hy : towerInclusion hqn bq * dr (Sum.inl i) =
          dr (Sum.inl i) * towerInclusion hpn ap :=
        (double_exact_at hpn hqn _ _ ap bq).2 ⟨rfl,v,rfl,rfl⟩
      refine ⟨Sum.inl (i,l),a*ap,b*bq,?_ ,?_⟩
      · change towerInclusion hpm (a*ap) * partialRepAt _ _ (by omega) l =
          x * towerInclusion hqm (b*bq)
        have hv' : towerInclusion hpm ap * partialRepAt _ _ (by omega) l = x' * towerInclusion hqm bq := by
          simpa only [ap,bq,incl_comp] using hv
        simp only [map_mul,mul_assoc]
        rw [hv',← mul_assoc _ x',hx,mul_assoc]
      · change towerInclusion hqn (b*bq) * dr (Sum.inl i) = y * towerInclusion hpn (a*ap)
        change towerInclusion hqn b * dr (Sum.inl i) = y * towerInclusion hpn a at h
        simp only [map_mul,mul_assoc]
        rw [hy,← mul_assoc _ (dr (Sum.inl i)),h,mul_assoc]
  · rintro (⟨i,l⟩|⟨i,l⟩) (⟨j,k⟩|⟨j,k⟩) ⟨a,b,h₁,h₂⟩
    · have h := (double_exact_at hpn hqn (Sum.inl i) (Sum.inl j) a b).1 h₂
      have hij := Sum.inl.inj h.1
      obtain ⟨v,rfl,rfl⟩ := h.2
      change towerInclusion hpm (towerInclusion (Nat.min_le_left p q) v) *
          partialRepAt (min p q) m (by omega) l = partialRepAt (min p q) m (by omega) k *
          towerInclusion hqm (towerInclusion (Nat.min_le_right p q) v) at h₁
      have hlk := (partial_at (show min p q ≤ m by omega)).unique
        ⟨v,by simpa only [incl_comp] using h₁⟩
      cases hij
      cases hlk
      rfl
    · have h := (double_exact_at hpn hqn (Sum.inl i) (Sum.inr j) a b).1 h₂
      have he := h.1
      nomatch he
    · have h := (double_exact_at hpn hqn (Sum.inr i) (Sum.inl j) a b).1 h₂
      have he := h.1
      nomatch he
    · have h := (double_exact_at hpn hqn (Sum.inr i) (Sum.inr j) a b).1 h₂
      have hij := Sum.inr.inj h.1
      obtain ⟨ha,hb⟩ := h.2
      subst a
      subst b
      change towerInclusion hpm 1 * l = k * towerInclusion hqm 1 at h₁
      have hlk : l = k := by simpa using h₁
      cases hij
      cases hlk
      rfl


def coEquiv (H : Type*) [Group H] : H × H × WreathCubic.C2 ≃ WreathCubic.W H where
  toFun x := co x.1 x.2.1 x.2.2
  invFun x := (x.left 1,x.left z,x.right)
  left_inv := by rintro ⟨a,b,e⟩; simp [WreathDoubleCoset.coords,z_ne]
  right_inv := co_all

instance finiteA (n : Nat) : Finite (A n) := by
  induction n with
  | zero =>
    change Finite PUnit
    infer_instance
  | succ n ih =>
    exact Finite.of_equiv _ (coEquiv (A n))

instance finiteCos (p d : Nat) : Finite (CosetLabels p d) := by
  induction d with
  | zero => change Finite PUnit; infer_instance
  | succ d ih =>
    change Finite (CosetLabels p d × A (p+d) × C2)
    infer_instance

instance finiteConj (s : Nat) : Finite (ConjLabels s) := by
  induction s with
  | zero => change Finite PUnit; infer_instance
  | succ s ih =>
    change Finite (Sym2 (ConjLabels s) ⊕ ConjLabels s)
    infer_instance

instance finitePart (s d : Nat) : Finite (PartialConjLabels s d) := by
  induction d with
  | zero => exact finiteConj s
  | succ d ih =>
    change Finite ((PartialConjLabels s d × A (s+d)) ⊕ (CosetLabels s d × A (s+d)))
    infer_instance

instance finiteOverlap (t d : Nat) : Finite (OverlapLabels t d) := by
  induction d with
  | zero => change Finite PUnit; infer_instance
  | succ d ih =>
    change Finite (OverlapLabels t d × A (t+d))
    infer_instance

instance finiteDisjoint (p q d : Nat) : Finite (DisjointLabels p q d) := by
  induction d with
  | zero => change Finite Empty; infer_instance
  | succ d ih =>
    change Finite ((DisjointLabels p q d × A (max p q+d)) ⊕
      (CosetLabels q (max p q+d-q) × CosetLabels p (max p q+d-p)))
    infer_instance

instance finiteMixed (m n p q : Nat) : Finite (MixedLabels m n p q) := by
  unfold MixedLabels
  infer_instance

lemma npos (n : Nat) : 0 < N n := Nat.card_pos

lemma nsucc (n : Nat) : N (n+1) = 2 * N n * N n := by
  have he := Nat.card_congr (coEquiv (A n)).symm
  have hc : Nat.card WreathCubic.C2 = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card,ZMod.card]
  change Nat.card (WreathCubic.W (A n)) = _
  rw [he,Nat.card_prod,Nat.card_prod,hc]
  change N n * (N n * 2) = _
  ring

lemma cos_card {p n : Nat} (h : p ≤ n) :
    N p * Nat.card (CosetLabels p (n-p)) = N n := by
  exact (Nat.card_prod _ _).symm.trans (Nat.card_congr (Equiv.ofBijective _ (cos_left h)))

lemma cos_card_gap (p d : Nat) :
    N p * Nat.card (CosetLabels p d) = N (p+d) := by
  exact (Nat.card_prod _ _).symm.trans (Nat.card_congr (Equiv.ofBijective _ (cos_gap p d)))

lemma overlap_card (t d : Nat) : Nat.card (OverlapLabels t d) = Pgap t d := by
  induction d with
  | zero => change Nat.card PUnit = 1; exact Nat.card_unique
  | succ d ih =>
    change Nat.card (OverlapLabels t d × A (t+d)) = Pgap t d * N (t+d)
    rw [Nat.card_prod,ih]
    rfl

lemma part_card (s d : Nat) :
    Nat.card (PartialConjLabels s d) = Nat.card (CosetLabels s d) + (c s-1)*Pgap s d := by
  induction d with
  | zero =>
    change c s = Nat.card PUnit + (c s-1)*1
    rw [Nat.card_unique,mul_one]
    have hn : Nonempty (ConjLabels s) := by
      induction s with
      | zero => exact ⟨PUnit.unit⟩
      | succ s ih => exact ⟨Sum.inr ih.some⟩
    have hc : 0 < c s := Nat.card_pos
    omega
  | succ d ih =>
    change Nat.card ((PartialConjLabels s d × A (s+d)) ⊕ (CosetLabels s d × A (s+d))) =
      Nat.card (CosetLabels s d × A (s+d) × C2) + (c s-1)*(Pgap s d * N (s+d))
    rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod,ih]
    have hc : Nat.card C2 = 2 := by
      change Nat.card (ZMod 2) = 2
      rw [Nat.card_eq_fintype_card,ZMod.card]
    rw [hc]
    change (_ + _) * N (s+d) + _ * N (s+d) = _ * (N (s+d) * 2) + _
    ring

lemma double_card (p q d : Nat) :
    N (max p q+d) = N (max p q) * Pgap (max p q) d +
      N p * N q * Nat.card (DisjointLabels p q d) := by
  induction d with
  | zero =>
    change N (max p q) = N (max p q) * 1 + N p * N q * Nat.card Empty
    simp
  | succ d ih =>
    change N (max p q+d+1) = _
    rw [nsucc (max p q+d)]
    change 2 * N (max p q+d) * N (max p q+d) =
      N (max p q) * (Pgap (max p q) d * N (max p q+d)) +
        N p * N q * Nat.card ((DisjointLabels p q d × A (max p q+d)) ⊕
          (CosetLabels q (max p q+d-q) × CosetLabels p (max p q+d-p)))
    rw [Nat.card_sum,Nat.card_prod,Nat.card_prod]
    have hp := cos_card (by omega : p ≤ max p q+d)
    have hq := cos_card (by omega : q ≤ max p q+d)
    calc
      _ = N (max p q+d) * N (max p q+d) + N (max p q+d) * N (max p q+d) := by ring
      _ = _ := by
        conv_lhs =>
          congr
          · congr
            · rw [ih]
            · skip
          · congr
            · rw [← hq]
            · rw [← hp]
        change _ = _ + N p * N q * (_ * N (max p q+d) + _)
        ring

lemma pgap_add (a b d : Nat) :
    Pgap a (b+d) = Pgap a b * Pgap (a+b) d := by
  induction d with
  | zero => simp [Pgap]
  | succ d ih =>
    change Pgap a (b+d) * N (a+(b+d)) = Pgap a b * (Pgap (a+b) d * N (a+b+d))
    rw [ih,Nat.add_assoc,mul_assoc]

lemma pcomp {a b d : Nat} (hab : a ≤ b) (hbd : b ≤ d) :
    P a d = P a b * P b d := by
  unfold P
  have hh : d-a = (b-a)+(d-b) := by omega
  rw [hh,pgap_add,Nat.add_sub_of_le hab]

lemma mixed_card {m n p q : Nat} (hpm : p ≤ m) (hpn : p ≤ n)
    (hqm : q ≤ m) (hqn : q ≤ n) :
    Nat.card (MixedLabels m n p q) =
      N m*N n/(N p*N q) + (c (min p q)-1)*P p m*P q n := by
  let s := min p q
  let t := max p q
  let O := P t n
  let C := Nat.card (CosetLabels s (m-s))
  let D := Nat.card (DisjointLabels p q (n-t))
  have hs : s ≤ m := by omega
  have ht : t ≤ n := by omega
  have hC : N s * C = N m := cos_card hs
  have hD : N n = N t * O + N p * N q * D := by
    have h := double_card p q (n-t)
    change N (t+(n-t)) = N t * O + _ at h
    simpa only [Nat.add_sub_of_le ht] using h
  have hst : N s * N t = N p * N q := by
    rcases le_total p q with h|h
    · simp [s,t,min_eq_left h,max_eq_right h]
    · simp [s,t,min_eq_right h,max_eq_left h,mul_comm]
  have hmul : N p * N q * (O*C + D*N m) = N m*N n := by
    rw [hD]
    calc
      _ = (N s * C) * (N t * O) + N m * (N p * N q * D) := by
        rw [← hst]
        ring
      _ = _ := by rw [hC,mul_add]
  have hdiv : N m*N n/(N p*N q) = O*C + D*N m := by
    rw [← hmul,Nat.mul_div_cancel_left _ (Nat.mul_pos (npos p) (npos q))]
  have hP : P s m * O = P p m * P q n := by
    rcases le_total p q with h|h
    · simp [s,t,O,min_eq_left h,max_eq_right h]
    · dsimp [s,t,O]
      rw [min_eq_right h,max_eq_left h,pcomp h hpm,pcomp h hpn]
      ring
  unfold MixedLabels
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,overlap_card,part_card,hdiv]
  change O * (C + (c s-1)*P s m) + D*N m =
    O*C + D*N m + (c s-1)*P p m*P q n
  rw [mul_assoc (c s-1),← hP]
  ring


section
universe u
variable {G H P : Type u} [Group G] [Group H] [Group P]

abbrev Span (f : P →* G) (h : P →* H) := (indBiset f).tensor (resBiset h)

abbrev bp (f : P →* G) (h : P →* H) (x : G) (y : H) :
    (Span f h).carrier := (indBiset f).pair (resBiset h) x y

lemma bp_eq (f : P →* G) (h : P →* H) {x x' : G} {y y' : H} :
    bp f h x y = bp f h x' y' ↔ ∃ a : P, x = x' * f a ∧ h a * y = y' := by
  change Quotient.mk (Biset.balance (indBiset f) (resBiset h)) (x,y) =
      Quotient.mk (Biset.balance (indBiset f) (resBiset h)) (x',y') ↔ _
  rw [Quotient.eq]
  change (∃ a : P, 1*x*(f a)⁻¹ = x' ∧ h a*y*1⁻¹ = y') ↔ _
  simp [mul_inv_eq_iff_eq_mul]

lemma bp_act (f : P →* G) (h : P →* H) (g : G × H) (x : G) (y : H) :
    (Span f h).act g (bp f h x y) = bp f h (g.1*x) (y*g.2⁻¹) := by
  change bp f h (g.1*x*(f 1)⁻¹) (h 1*y*g.2⁻¹) = _
  rw [map_one,map_one,inv_one,mul_one,one_mul]

lemma bp_cover (f : P →* G) (h : P →* H) (x : (Span f h).carrier) :
    ∃ (g : G) (k : H), bp f h g k = x := by
  exact Quotient.inductionOn x (fun p => ⟨p.1,p.2,rfl⟩)

def diagHom (f : P →* G) (h : P →* H) : P →* G × H where
  toFun a := (f a,h a)
  map_one' := by simp
  map_mul' := by simp

lemma bp_stab (f : P →* G) (h : P →* H) (g : G × H) :
    (Span f h).act g (bp f h 1 1) = bp f h 1 1 ↔ ∃ a, diagHom f h a = g := by
  rw [bp_act,mul_one,one_mul,bp_eq]
  simp only [one_mul, diagHom, MonoidHom.coe_mk, OneHom.coe_mk, Prod.ext_iff,
    mul_inv_eq_iff_eq_mul]
  simp [eq_comm]

end

lemma bp_mixed {m n p q : Nat} (hpm : p ≤ m) (hpn : p ≤ n)
    (hqm : q ≤ m) (hqn : q ≤ n) (x y : A m × A n) :
    (∃ a : A p,
      (spanBiset m n q hqm hqn).act (diagHom (towerInclusion hpm) (towerInclusion hpn) a)
        (bp (towerInclusion hqm) (towerInclusion hqn) x.1 x.2) =
        bp (towerInclusion hqm) (towerInclusion hqn) y.1 y.2) ↔
      MixRel hpm hpn hqm hqn x y := by
  change (∃ a : A p, (Span _ _).act _ _ = _) ↔ _
  simp only [bp_act,bp_eq,diagHom,MonoidHom.coe_mk,OneHom.coe_mk,← mul_assoc,
    mul_inv_eq_iff_eq_mul,MixRel]


section
universe u v
variable {G H : Type u} [Group G] [Group H]

@[simp] lemma act_single (X : Biset G H) (g : G × H) (x : X.carrier) (c : ℂ) :
    X.actLinear ℂ g (Finsupp.single x c) = Finsupp.single (X.act g x) c :=
  Finsupp.mapDomain_single

lemma single_ext {X : Type*} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : (X →₀ ℂ) →ₗ[ℂ] V} (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) :
    f = g := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext
  intro c
  change f (Finsupp.single x c) = g (Finsupp.single x c)
  have he : Finsupp.single x c = c • Finsupp.single x (1 : ℂ) := by
    rw [Finsupp.smul_single]
    simp
  rw [he,map_smul,map_smul,h]

lemma act_eval (Y : Biset G H) (g : G × H) (v : Y.carrier →₀ ℂ) (y : Y.carrier) :
    (Y.actLinear ℂ g v) (Y.act g y) = v y := by
  apply Finsupp.mapDomain_apply
  intro a b h
  have he := congrArg (Y.act g⁻¹) h
  rwa [← Y.mul_act, ← Y.mul_act, inv_mul_cancel, Y.one_act,Y.one_act] at he

lemma lin_mul (Y : Biset G H) (g h : G × H) (v : Y.carrier →₀ ℂ) :
    Y.actLinear ℂ (g*h) v = Y.actLinear ℂ g (Y.actLinear ℂ h v) := by
  have he : Y.actLinear ℂ (g*h) = (Y.actLinear ℂ g).comp (Y.actLinear ℂ h) := by
    apply single_ext
    intro x
    simp [Y.mul_act]
  exact LinearMap.congr_fun he v

lemma extend_equiv (X Y : Biset G H) (x0 : X.carrier)
    (ht : ∀ x, ∃ g, X.act g x0 = x) (v : Y.carrier →₀ ℂ)
    (hv : ∀ g, X.act g x0 = x0 → Y.actLinear ℂ g v = v) :
    ∃ f : WreathHomBridge.equivariant ℂ X Y, ∀ g,
      f.val (Finsupp.single (X.act g x0) 1) = Y.actLinear ℂ g v := by
  classical
  let t (x : X.carrier) := (ht x).choose
  have ht' (x : X.carrier) : X.act (t x) x0 = x := (ht x).choose_spec
  let w (x : X.carrier) := Y.actLinear ℂ (t x) v
  have hw (g : G × H) : w (X.act g x0) = Y.actLinear ℂ g v := by
    let k := (t (X.act g x0))⁻¹ * g
    have hk : X.act k x0 = x0 := by
      dsimp [k]
      rw [X.mul_act]
      calc
        X.act (t (X.act g x0))⁻¹ (X.act g x0) =
            X.act (t (X.act g x0))⁻¹ (X.act (t (X.act g x0)) x0) :=
          congrArg (X.act (t (X.act g x0))⁻¹) (ht' _).symm
        _ = x0 := by rw [← X.mul_act,inv_mul_cancel,X.one_act]
    have he : t (X.act g x0) * k = g := by simp [k,← mul_assoc]
    calc
      w (X.act g x0) = Y.actLinear ℂ (t (X.act g x0)) (Y.actLinear ℂ k v) := by rw [hv k hk]
      _ = Y.actLinear ℂ g v := by rw [← lin_mul,he]
  let f : (X.carrier →₀ ℂ) →ₗ[ℂ] Y.carrier →₀ ℂ :=
    Finsupp.lsum ℂ (fun x => LinearMap.toSpanSingleton ℂ _ (w x))
  have hf (x : X.carrier) : f (Finsupp.single x 1) = w x := by
    simp [f,Finsupp.lsum_single]
  refine ⟨⟨f,?_⟩,fun g => (hf _).trans (hw g)⟩
  intro g a
  have he : f.comp (X.actLinear ℂ g) = (Y.actLinear ℂ g).comp f := by
    apply single_ext
    intro x
    simp only [LinearMap.comp_apply,act_single,hf]
    rw [← ht' x,← X.mul_act,hw,hw,lin_mul]
  exact LinearMap.congr_fun he a

lemma orbit_basis {P : Type*} [Group P] [Fintype P]
    {L : Type v} [Finite L]
    (X Y : Biset G H) (F : P →* G × H) (x0 : X.carrier) (r : L → Y.carrier)
    (ht : ∀ x, ∃ g, X.act g x0 = x)
    (hs : ∀ g, X.act g x0 = x0 ↔ ∃ a : P, F a = g)
    (hr : Reps (fun x y => ∃ a : P, Y.act (F a) x = y) r) :
    ∃ b : Module.Basis L ℂ (WreathHomBridge.equivariant ℂ X Y), ∀ l g,
      (b l).val (Finsupp.single (X.act g x0) 1) =
        ∑ a : P, Finsupp.single (Y.act g (Y.act (F a) (r l))) 1 := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  let V := WreathHomBridge.equivariant ℂ X Y
  let v (l : L) : Y.carrier →₀ ℂ := ∑ a : P, Finsupp.single (Y.act (F a) (r l)) 1
  have vinv (l : L) (g : G × H) (hg : X.act g x0 = x0) :
      Y.actLinear ℂ g (v l) = v l := by
    obtain ⟨a,rfl⟩ := (hs g).mp hg
    dsimp [v]
    rw [map_sum]
    simp only [act_single,← Y.mul_act,← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun k : P => Finsupp.single (Y.act (F k) (r l)) (1 : ℂ))
  have fex (l : L) := extend_equiv X Y x0 ht (v l) (vinv l)
  choose f hf using fex
  have hf0 (l : L) : (f l).val (Finsupp.single x0 1) = v l := by
    rw [← X.one_act x0, hf]
    exact vinv l 1 (X.one_act x0)
  let w (l : L) := v l (r l)
  have wn (l : L) : w l ≠ 0 := by
    let fnum (a : P) : ℕ := if Y.act (F a) (r l) = r l then 1 else 0
    have hfnum : fnum 1 = 1 := by simp [fnum,Y.one_act]
    have hw : w l = ((∑ a : P, fnum a : ℕ) : ℂ) := by
      simp only [w,v,Finsupp.finsetSum_apply,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : Y.act (F a) (r l) = r l
      · simp [fnum,h]
      · simp [fnum,h]
    have hp : 1 ≤ ∑ a : P, fnum a := by
      rw [← hfnum]
      exact Finset.single_le_sum (fun a _ => Nat.zero_le _) (Finset.mem_univ (1 : P))
    rw [hw]
    exact_mod_cast (show (∑ a : P, fnum a) ≠ 0 by omega)
  have vz (i j : L) (h : i ≠ j) : v i (r j) = 0 := by
    simp only [v,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro a _
    exact Finsupp.single_eq_of_ne (fun he => h (hr.unique ⟨a,he.symm⟩))
  let E : V →ₗ[ℂ] (L → ℂ) :=
    { toFun := fun f l => (w l)⁻¹ * f.val (Finsupp.single x0 1) (r l)
      map_add' := by
        intro a b
        funext l
        change (w l)⁻¹ * (a.val (Finsupp.single x0 1) (r l) + b.val (Finsupp.single x0 1) (r l)) = _
        exact mul_add _ _ _
      map_smul' := by
        intro c a
        funext l
        change (w l)⁻¹ * (c * a.val (Finsupp.single x0 1) (r l)) =
          c * ((w l)⁻¹ * a.val (Finsupp.single x0 1) (r l))
        ring }
  have Eeval (i : L) : E (f i) = Pi.single i 1 := by
    funext j
    change (w j)⁻¹ * (f i).val (Finsupp.single x0 1) (r j) = (Pi.single (M := fun _ : L => ℂ) i 1) j
    rw [hf0]
    by_cases h : j=i
    · subst j
      change (w i)⁻¹ * w i = (Pi.single (M := fun _ : L => ℂ) i 1) i
      rw [inv_mul_cancel₀ (wn i),Pi.single_eq_same]
    · rw [vz i j (Ne.symm h),mul_zero,Pi.single_eq_of_ne h]
  have Einj : Function.Injective E := by
    intro a b hab
    apply Subtype.ext
    have hv : a.val (Finsupp.single x0 1) = b.val (Finsupp.single x0 1) := by
      ext y
      obtain ⟨l,k,rfl⟩ := hr.cover y
      have ha := a.property (F k) (Finsupp.single x0 1)
      have hb := b.property (F k) (Finsupp.single x0 1)
      have hk := (hs (F k)).2 ⟨k,rfl⟩
      simp only [act_single,hk] at ha hb
      rw [ha,hb,act_eval,act_eval]
      have he := congrFun hab l
      exact mul_left_cancel₀ (inv_ne_zero (wn l)) he
    apply single_ext
    intro x
    obtain ⟨g,rfl⟩ := ht x
    have ha := a.property g (Finsupp.single x0 1)
    have hb := b.property g (Finsupp.single x0 1)
    simpa only [act_single,hv,← hb] using ha
  have Esurj : Function.Surjective E := by
    intro w'
    refine ⟨∑ i : L, w' i • f i,?_⟩
    rw [map_sum]
    funext j
    simp only [map_smul,Eeval,Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      rw [Pi.single_eq_of_ne h.symm,smul_zero]
    · simp
  let e := LinearEquiv.ofBijective E ⟨Einj,Esurj⟩
  refine ⟨(Pi.basisFun ℂ L).map e.symm,?_⟩
  intro l g
  have he : e.symm (Pi.basisFun ℂ L l) = f l := by
    apply e.injective
    rw [e.apply_symm_apply,Pi.basisFun_apply]
    exact (Eeval l).symm
  rw [Module.Basis.map_apply,he,hf]
  simp [v,map_sum]

end


end TreeProof

open TreeProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_07776.main := by
  intro m n p q hpm hpn hqm hqn hne
  classical
  letI : Fintype (A p) := Fintype.ofFinite _
  let f := towerInclusion hpm
  let h := towerInclusion hpn
  let f' := towerInclusion hqm
  let h' := towerInclusion hqn
  let X := Span f h
  let Y := Span f' h'
  let r := mixedRepresentative m n p q hpm hpn hqm hqn
  let ry (l : MixedLabels m n p q) : Y.carrier := bp f' h' (r l).1 (r l).2
  have ht (x : X.carrier) : ∃ g, X.act g (bp f h 1 1) = x := by
    obtain ⟨g,k,rfl⟩ := bp_cover f h x
    refine ⟨(g,k⁻¹),?_⟩
    change (Span f h).act (g,k⁻¹) (bp f h 1 1) = _
    rw [bp_act]
    simp
  have hr : Reps (fun x y => ∃ a : A p, Y.act (diagHom f h a) x = y) ry := by
    constructor
    · intro y
      obtain ⟨g,k,rfl⟩ := bp_cover f' h' y
      obtain ⟨l,hl⟩ := (mixed_reps hpm hpn hqm hqn).cover (g,k)
      exact ⟨l,(bp_mixed hpm hpn hqm hqn (r l) (g,k)).2 hl⟩
    · intro i j hij
      exact (mixed_reps hpm hpn hqm hqn).unique
        ((bp_mixed hpm hpn hqm hqn (r i) (r j)).1 hij)
  obtain ⟨b,hb⟩ := orbit_basis X Y (diagHom f h) (bp f h 1 1) ry ht (bp_stab f h) hr
  constructor
  · refine ⟨b,?_⟩
    intro l g k
    have hh := hb l (g,k⁻¹)
    change (b l).val (Finsupp.single ((Span f h).act (g,k⁻¹) (bp f h 1 1)) 1) =
      _ at hh
    rw [bp_act] at hh
    simp only [Prod.fst,Prod.snd,mul_one,one_mul,inv_inv] at hh
    change (b l).val (Finsupp.single (bp f h g k) 1) =
      ∑ a : A p, Finsupp.single (bp f' h' (g*f a*(r l).1)
        ((r l).2*(h a)⁻¹*k)) 1
    rw [hh]
    apply Finset.sum_congr rfl
    intro a _
    change Finsupp.single ((Span f' h').act (g,k⁻¹)
      ((Span f' h').act (diagHom f h a) (bp f' h' (r l).1 (r l).2))) 1 = _
    simp only [bp_act,diagHom,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv,mul_assoc]
  · letI : Fintype (MixedLabels m n p q) := Fintype.ofFinite _
    change Module.finrank ℂ (WreathHomBridge.equivariant ℂ X Y) = _
    rw [Module.finrank_eq_card_basis b,← Nat.card_eq_fintype_card]
    exact mixed_card hpm hpn hqm hqn
