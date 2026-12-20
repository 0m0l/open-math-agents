import OMAStatements.S_mo_272560
import Mathlib
open OMA.S_mo_272560
namespace CMProof

abbrev cg {A : Type} (g : CommGrp A) : CommGroup A where
  one := g.one
  mul := g.mul
  inv := g.inv
  mul_assoc := g.mul_assoc
  mul_comm := g.mul_comm
  one_mul := g.one_mul
  mul_one a := (g.mul_comm _ _).trans (g.one_mul a)
  inv_mul_cancel a := (g.mul_comm _ _).trans (g.mul_inv a)

lemma countSum {n} (p : Fin n → Bool) :
    countBool n p = ∑ i, if p i then 1 else 0 := by
  induction n with
  | zero => simp [countBool]
  | succ n ih => rw [countBool, Fin.sum_univ_castSucc, ih]; rfl

lemma parity {n} (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → Fin n) (hf : Function.Involutive f) (hp : ∀ i, p (f i) ↔ p i) :
    countBool n (fun i => decide (p i)) % 2 =
    countBool n (fun i => decide (p i ∧ f i = i)) % 2 := by
  let e : Equiv.Perm (Fin n) := ⟨f,f,hf,hf⟩
  let a := fun i => if p i ∧ i < f i then 1 else 0
  rw [countSum, countSum]
  simp only [decide_eq_true_eq]
  have h : ∀ i, (if p i then 1 else 0) =
      (if p i ∧ f i = i then 1 else 0) + a i + a (e i) := by
    intro i
    change _ = _ + a (f i)
    simp only [a, hf i, hp i]
    by_cases hi : p i <;> simp [hi]; split_ifs <;> omega
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e a]
  omega

variable {A B C : Type} [CommGroup A] [CommGroup B] [CommGroup C]

def fixG (s : A →* A) : Subgroup A where
  carrier := {x | s x = x}
  one_mem' := map_one s
  mul_mem' {x y} hx hy := (map_mul s x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' {x} hx := (map_inv s x).trans (congrArg Inv.inv hx)

lemma fc {n} {g : CommGrp (Fin n)} (s : GrpInvolution g) :
    letI := cg g
    fixedCount s = Nat.card (fixG (MonoidHom.mk' s.act s.act_mul)) := by
  classical
  let _ := cg g
  unfold fixedCount
  rw [countSum]
  change _ = Nat.card {i // s.act i = i}
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

lemma first (n) (g : CommGrp (Fin n)) (s : GrpInvolution g) :
    n % 2 = fixedCount s % 2 ∧
    fixedCount s % 2 = twoTorsionFixedCount g s % 2 ∧
    (n % 2 = 0 ↔ ∃ x, x ≠ g.one ∧ s.act x = x ∧ g.mul x x = g.one) := by
  let _ := cg g
  let t : Fin n →* Fin n := MonoidHom.mk' s.act s.act_mul
  have h : n % 2 = fixedCount s % 2 := by
    simpa [fixedCount, countSum] using
      parity (fun _ : Fin n => True) s.act s.act_invol (fun _ => Iff.rfl)
  refine ⟨h, ?_, ?_⟩
  · have hi : ∀ i, t i⁻¹ = i⁻¹ ↔ t i = i := fun i => by rw [map_inv, inv_inj]
    have he : ∀ i : Fin n, i⁻¹ = i ↔ g.mul i i = (1 : Fin n) :=
      fun i => by rw [inv_eq_iff_mul_eq_one]; rfl
    change countBool n (fun i => decide (t i = i)) % 2 =
      countBool n (fun i => decide (t i = i ∧ g.mul i i = 1)) % 2
    simpa only [he] using parity (fun i => t i = i) Inv.inv inv_inv hi
  rw [h, fc, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hd
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := fixG t) 2 hd
    refine ⟨x.val, fun e => ?_, x.property, ?_⟩
    · have : x = 1 := Subtype.ext e
      simp [this] at hx
    · have hh := pow_orderOf_eq_one x
      rw [hx, sq] at hh
      exact congrArg Subtype.val hh
  · rintro ⟨x,hx,hs,h2⟩
    let y : fixG t := ⟨x,hs⟩
    have hn : y ≠ 1 := fun e => hx (congrArg Subtype.val e)
    have hy : y ^ 2 = 1 := by rw [sq]; exact Subtype.ext h2
    have ho := orderOf_dvd_of_pow_eq_one hy
    have he := (Nat.dvd_prime Nat.prime_two).mp ho
    rw [show 2 = orderOf y from (he.resolve_left (by simpa using hn)).symm]
    exact orderOf_dvd_natCard y

lemma hilbert (L : Type) (F : FieldStruct L) (s : QuadFieldInvolution F)
    (x : L) : F.mul x (s.act x) = F.one ↔
      ∃ y, y ≠ F.zero ∧ F.mul x (s.act y) = y := by
  let _ : Add L := ⟨F.add⟩
  let _ : Mul L := ⟨F.mul⟩
  let _ : Neg L := ⟨F.neg⟩
  let _ : Zero L := ⟨F.zero⟩
  let _ : One L := ⟨F.one⟩
  let _ := CommRing.ofMinimalAxioms F.add_assoc F.zero_add
    (fun a => (F.add_comm _ _).trans (F.add_neg a)) F.mul_assoc F.mul_comm
    F.one_mul F.left_distrib
  have sm : ∀ a b, s.act (a*b) = s.act a * s.act b := s.act_mul
  have sa : ∀ a b, s.act (a+b) = s.act a + s.act b := s.act_add
  have so : s.act 1 = 1 := by
    calc
      _ = s.act 1 * s.act (s.act 1) := by rw [s.act_invol, mul_one]
      _ = 1 := by rw [← sm, one_mul, s.act_invol]
  change x * s.act x = 1 ↔ ∃ y, y ≠ 0 ∧ x * s.act y = y
  constructor
  · intro hx
    have hh : ∃ a, a + x * s.act a ≠ 0 := by
      by_contra! h
      have h1 := h 1
      rw [so, mul_one] at h1
      obtain ⟨a,ha⟩ := s.nontrivial
      apply ha
      linear_combination s.act a * h1 - h a
    obtain ⟨a,ha⟩ := hh
    exact ⟨_,ha, by rw [sa, sm, s.act_invol, mul_add, ← mul_assoc, hx, one_mul, add_comm]⟩
  · rintro ⟨y,hy,he⟩
    have h := congrArg s.act he
    rw [sm, s.act_invol] at h
    calc
      _ = x * s.act x * (y * F.inv y) := by rw [show y * F.inv y = 1 from F.mul_inv_cancel y hy, mul_one]
      _ = 1 := by rw [← mul_assoc, mul_assoc x, h, he]; exact F.mul_inv_cancel y hy

lemma idx {X : Type} (g : CommGrp X) {S H : X → Prop} {k}
    (h : HasIndex g S H k) :
    letI := cg g
    ∀ U V : Subgroup X, (∀ x, S x ↔ x ∈ U) → (∀ x, H x ↔ x ∈ V) →
      V.relIndex U = k := by
  let _ := cg g
  intro U V hu hv
  obtain ⟨r,hr,hc,hi⟩ := h
  let a : Fin k → U := fun i => ⟨r i,(hu _).mp (hr i)⟩
  let q : Fin k → U ⧸ V.subgroupOf U := fun i => ↑(a i)
  change Nat.card (U ⧸ V.subgroupOf U) = k
  rw [← Nat.card_fin k]
  symm
  apply Nat.card_eq_of_bijective q
  constructor
  · intro i j e
    apply hi i j
    apply (hv _).mpr
    change r i * (r j)⁻¹ ∈ V
    rw [mul_comm]
    change (a j)⁻¹ * a i ∈ V.subgroupOf U
    exact QuotientGroup.eq.mp (show (↑(a j) : U ⧸ V.subgroupOf U) = ↑(a i) from e.symm)
  · intro z
    induction z using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨i,hi'⟩ := hc x ((hu _).mpr x.property)
      refine ⟨i, QuotientGroup.eq.mpr ?_⟩
      change (r i)⁻¹ * x.val ∈ V
      rw [mul_comm]
      exact (hv _).mp hi'

def D (s : A →* A) : A →* A := MonoidHom.mk' (fun x => x * (s x)⁻¹)
  (by intros; simp only [map_mul, mul_inv_rev]; ac_rfl)

def N (s : A →* A) : A →* A := MonoidHom.mk' (fun x => x * s x)
  (by intros; simp only [map_mul]; ac_rfl)

lemma dk (s : A →* A) : (D s).ker = fixG s := by
  ext x
  change x * (s x)⁻¹ = 1 ↔ s x = x
  rw [mul_inv_eq_one, eq_comm]

lemma connect (i : A →* B) (p : B →* C) (hi : Function.Injective i)
    (hp : Function.Surjective p) (ex : p.ker = i.range)
    (a : A →* A) (b : B →* B) (c : C →* C)
    (l : ∀ x, i (a x) = b (i x)) (r : ∀ x, p (b x) = c (p x)) :
    (b.ker.map p).relIndex c.ker = a.range.relIndex (b.range.comap i) := by
  have ht : c.ker.comap p = p.ker.comap b := by
    ext x
    change c (p x) = 1 ↔ p (b x) = 1
    rw [r]
  have ha : a.range.map i = p.ker.map b := by
    rw [ex]
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨_,⟨u,rfl⟩,(l u).symm⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨_,⟨u,rfl⟩,l u⟩
  calc
    _ = (b.ker.map p).relIndex ((c.ker.comap p).map p) := by
      rw [Subgroup.map_comap_eq_self_of_surjective hp]
    _ = (p.ker.map b).relIndex ((p.ker.comap b).map b) := by
      rw [← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap,
        Subgroup.comap_map_eq, Subgroup.comap_map_eq, ht, sup_comm]
    _ = (a.range.map i).relIndex ((b.range.comap i).map i) := by
      rw [ha, Subgroup.map_comap_eq, Subgroup.map_comap_eq, ex, inf_comm]
    _ = _ := Subgroup.relIndex_map_map_of_injective _ _ hi

lemma dc {s : A →* A} {t : B →* B} {f : A →* B}
    (h : ∀ x, f (s x) = t (f x)) (x) : f (D s x) = D t (f x) := by
  change f (x * (s x)⁻¹) = f x * (t (f x))⁻¹
  rw [map_mul, map_inv, h]

lemma nc {s : A →* A} {t : B →* B} {f : A →* B}
    (h : ∀ x, f (s x) = t (f x)) (x) : f (N s x) = N t (f x) := by
  change f (x * s x) = f x * t (f x)
  rw [map_mul, h]

lemma normFix (s : A →* A) (hs : Function.Involutive s) :
    (N s).range ≤ fixG s := by
  rintro _ ⟨x,rfl⟩
  change s (x * s x) = x * s x
  rw [map_mul, hs x, mul_comm]

lemma vanish (s : A →* A) (hs : Function.Involutive s)
    (hv : (N s).ker ≤ (D s).range) : (D s).range = (N s).ker := by
  refine le_antisymm ?_ hv
  rintro _ ⟨x,rfl⟩
  change x * (s x)⁻¹ * s (x * (s x)⁻¹) = 1
  rw [map_mul, map_inv, hs x]
  group

lemma pull {s : A →* A} {t : B →* B} {i : A →* B}
    (hi : Function.Injective i) (l : ∀ x, i (s x) = t (i x)) :
    (fixG t).comap i = fixG s := by
  ext x
  change t (i x) = i x ↔ s x = x
  rw [← l, hi.eq_iff]

lemma push {s : A →* A} {t : B →* B} {i : A →* B}
    (l : ∀ x, i (s x) = t (i x)) : (fixG s).map i ≤ fixG t := by
  rintro _ ⟨x,hx,rfl⟩
  change t (i x) = i x
  rw [← l, show s x = x from hx]

lemma snake (i : A →* B) (p : B →* C) (hi : Function.Injective i)
    (hp : Function.Surjective p) (ex : p.ker = i.range)
    (s : A →* A) (t : B →* B) (u : C →* C)
    (l : ∀ x, i (s x) = t (i x)) (r : ∀ x, p (t x) = u (p x))
    (hv : (D t).range = (N t).ker) :
    ((fixG t).map p).relIndex (fixG u) = (D s).range.relIndex (N s).ker := by
  have h := connect i p hi hp ex (D s) (D t) (D u) (dc l) (dc r)
  have he : (N t).ker.comap i = (N s).ker := by
    ext x
    change N t (i x) = 1 ↔ N s x = 1
    rw [← nc l, ← map_one i, hi.eq_iff]
  rwa [dk, dk, hv, he] at h

lemma arith {c h r k n t s q : ℕ} (a : c * h = r * k) (b : 0 < h)
    (d : r = 2 ^ t) (e : k * s = 2 ^ (n-1) * h) (f : q * s = 2 ^ n) (hn : 1 ≤ n) :
    c * s = 2 ^ (t+n-1) ∧ (2 ≤ t → c % 2 = 0) ∧
    (t = 1 → (c % 2 = 0 ↔ q ≠ 1)) := by
  have g : c * s = 2 ^ (t+n-1) := by
    apply Nat.eq_of_mul_eq_mul_right b
    rw [mul_right_comm, a, mul_assoc, e, d, ← mul_assoc, ← pow_add,
      show t + (n-1) = t+n-1 by omega]
  have hs : 0 < s := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at f; exact (by positivity : 0 < (2:ℕ)^n).ne f)
  refine ⟨g, ?_, ?_⟩
  · intro ht
    have hc : c = 2 * (2 ^ (t-2) * q) := by
      apply Nat.eq_of_mul_eq_mul_right hs
      rw [g, mul_assoc 2, mul_assoc _ q, f, ← pow_add, ← pow_succ',
        show t-2+n+1 = t+n-1 by omega]
    omega
  · intro ht
    have hc : c = q := Nat.eq_of_mul_eq_mul_right hs (by
      rw [g, f, show t+n-1 = n by omega])
    subst c
    constructor
    · omega
    · intro hq
      by_contra ho
      have hh : Odd q := ⟨q/2, by omega⟩
      exact hq (((Nat.coprime_two_left.mpr hh).pow_left n).symm.eq_one_of_dvd ⟨s,f.symm⟩)

lemma cm (m r : ℕ) (hm : 0 < m) :
    HasIndex (cmUnitGrp m r hm)
      (isCocycle (cmUnitGrp m r hm) (cmUnitInvolution m r hm))
      (isCoboundary (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) 2 ∧
    HasIndex (cmUnitGrp m r hm)
      (isFixed (cmUnitInvolution m r hm))
      (isNorm (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) (2 ^ (r + 1)) := by
  let _ : NeZero (2*m) := ⟨by omega⟩
  let g := cmUnitGrp m r hm
  let s := cmUnitInvolution m r hm
  have coc (x : CMUnitMod m r) : isCocycle g s x ↔ ∀ i, x.2 i = 0 := by
    change (x.1 + -x.1, fun i => x.2 i + x.2 i) = ((0 : Fin (2*m)), fun _ => (0:ℤ)) ↔ _
    simp [funext_iff]
  have cob (x y : CMUnitMod m r) :
      isCoboundary g s (g.mul x (g.inv y)) ↔
      x.1.val % 2 = y.1.val % 2 ∧ x.2 = y.2 := by
    change (∃ v : CMUnitMod m r, (x.1 + -y.1, fun i => x.2 i + -y.2 i) =
      (v.1 + -(-v.1), fun i => v.2 i + -v.2 i)) ↔ _
    simp only [neg_neg, add_neg_cancel, Prod.mk.injEq, funext_iff, add_neg_eq_zero]
    constructor
    · rintro ⟨v,h,h'⟩
      have hh := congrArg Fin.val (show x.1 = v.1 + v.1 + y.1 by
        rw [← h, add_assoc, neg_add_cancel, add_zero])
      simp only [Fin.val_add] at hh
      rw [Nat.mod_add_mod] at hh
      have h2 := congrArg (· % 2) hh
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)] at h2
      exact ⟨by omega,h'⟩
    · rintro ⟨h,h'⟩
      let v : Fin (2*m) := ⟨x.1.val / 2, by omega⟩
      let w : Fin (2*m) := ⟨y.1.val / 2, by omega⟩
      refine ⟨(v-w, fun _ => 0), ?_, h'⟩
      change x.1 + -y.1 = v-w + (v-w)
      have he : x.1 + (w+w) = y.1 + (v+v) := by
        apply Fin.ext
        simp only [Fin.val_add, Nat.add_mod_mod, v, w]
        congr 1
        omega
      rw [← sub_eq_add_neg, sub_add_sub_comm, sub_eq_sub_iff_add_eq_add]
      exact he.trans (add_comm _ _)
  constructor
  · let rep : Fin 2 → CMUnitMod m r := fun i => (⟨i.val,by omega⟩,fun _ => 0)
    refine ⟨rep, fun i => (coc _).mpr (fun _ => rfl), ?_, ?_⟩
    · intro x hx
      exact ⟨⟨x.1.val % 2, by omega⟩,(cob _ _).mpr ⟨by simp [rep],funext ((coc x).mp hx)⟩⟩
    · intro i j h
      have hh := ((cob _ _).mp h).1
      simp only [rep] at hh
      exact Fin.ext (by omega)
  · have fix (x : CMUnitMod m r) :
        isFixed s x ↔ x.1.val = 0 ∨ x.1.val = m := by
      change ((⟨(2*m-x.1.val) % (2*m),_⟩ : Fin (2*m)),x.2) = x ↔ _
      rw [Prod.ext_iff, Fin.ext_iff]
      by_cases h : x.1.val = 0
      · simp [h]
      · simp [h, Nat.mod_eq_of_lt (show 2*m-x.1.val < 2*m by omega)]
        omega
    have norm (x y : CMUnitMod m r) :
        isNorm g s (g.mul x (g.inv y)) ↔
        x.1 = y.1 ∧ ∀ i, x.2 i % 2 = y.2 i % 2 := by
      change (∃ v : CMUnitMod m r, (x.1 + -y.1, fun i => x.2 i + -y.2 i) =
        (v.1 + -v.1, fun i => v.2 i + v.2 i)) ↔ _
      simp only [add_neg_cancel, Prod.mk.injEq, funext_iff, add_neg_eq_zero]
      constructor
      · rintro ⟨v,h,h'⟩
        exact ⟨h,fun i => by have := h' i; omega⟩
      · rintro ⟨h,h'⟩
        refine ⟨(0,fun i => (x.2 i - y.2 i)/2),h,?_⟩
        intro i
        have := h' i
        dsimp
        omega
    let T := Fin 2 × (Fin r → Fin 2)
    let e : Fin (2^(r+1)) ≃ T := Fintype.equivOfCardEq (by
      simp [T, pow_succ, Nat.mul_comm])
    let rep : T → CMUnitMod m r := fun u =>
      (⟨if u.1.val = 0 then 0 else m, by split <;> omega⟩,fun i => (u.2 i).val)
    refine ⟨fun i => rep (e i), ?_, ?_, ?_⟩
    · intro i
      apply (fix _).mpr
      simp only [rep]
      split <;> simp
    · intro x hx
      let u : T := (if x.1.val = 0 then 0 else 1,
        fun i => ⟨(x.2 i % 2).toNat, by omega⟩)
      refine ⟨e.symm u, (norm _ _).mpr ?_⟩
      simp only [e.apply_symm_apply]
      constructor
      · apply Fin.ext
        rcases (fix _).mp hx with h|h
        · simp [rep,u,h]
        · simp [rep,u,h,hm.ne']
      · intro i
        simp only [rep,u]
        omega
    · intro i j h
      obtain ⟨h1,h2⟩ := (norm _ _).mp h
      apply e.injective
      apply Prod.ext
      · have := congrArg Fin.val h1
        simp only [rep] at this
        apply Fin.ext
        split_ifs at this <;> omega
      · funext l
        have := h2 l
        simp only [rep] at this
        apply Fin.ext
        omega

lemma residues (x : ℤ) :
    (x*x) % 3 = 0 ∨ (x*x) % 3 = 1 := by
  rw [Int.mul_emod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

end CMProof
open CMProof

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_272560.main := by
  refine ⟨first, fun L F s _ x _ => hilbert L F s x, ?_, ?_⟩
  · intro E M P I h S h1 r k hh hr hk
    let _ := cg S.grpE
    let _ := cg S.grpM
    let _ := cg S.grpP
    let _ := cg S.grpI
    let _ := cg S.grpC
    let a : E →* E := MonoidHom.mk' S.σE.act S.σE.act_mul
    let b : M →* M := MonoidHom.mk' S.σM.act S.σM.act_mul
    let c : P →* P := MonoidHom.mk' S.σP.act S.σP.act_mul
    let d : I →* I := MonoidHom.mk' S.σI.act S.σI.act_mul
    let e : Fin h →* Fin h := MonoidHom.mk' S.σC.act S.σC.act_mul
    let i : E →* M := MonoidHom.mk' S.ιE S.ιE_mul
    let p : M →* P := MonoidHom.mk' S.πP S.πP_mul
    let j : P →* I := MonoidHom.mk' S.ιP S.ιP_mul
    let z : I →* Fin h := MonoidHom.mk' S.πC S.πC_mul
    have li : ∀ x, i (a x) = b (i x) := S.ιE_eqv
    have lp : ∀ x, p (b x) = c (p x) := S.πP_eqv
    have lj : ∀ x, j (c x) = d (j x) := S.ιP_eqv
    have lz : ∀ x, z (d x) = e (z x) := S.πC_eqv
    have ii : Function.Injective i := fun _ _ => S.ιE_inj _ _
    have ij : Function.Injective j := fun _ _ => S.ιP_inj _ _
    have xp : p.ker = i.range := Subgroup.ext S.exact_EM
    have xz : z.ker = j.range := Subgroup.ext S.exact_PI
    have vb := vanish b S.σM.act_invol (by
      intro x hx
      obtain ⟨v,hv⟩ := S.h90 x hx
      exact ⟨v,hv.symm⟩)
    have vd := vanish d S.σI.act_invol (by
      intro x hx
      obtain ⟨v,hv⟩ := S.h1I x hx
      exact ⟨v,hv.symm⟩)
    let U := (N b).range.comap i
    have uf : U ≤ fixG a := by
      rw [← pull ii li]
      exact Subgroup.comap_mono (normFix b S.σM.act_invol)
    have un : ∀ x, isUnitFieldNorm S x ↔ x ∈ U := by
      intro x
      constructor
      · rintro ⟨_,v,hv⟩
        exact ⟨v,hv.symm⟩
      · intro hx
        refine ⟨uf hx, ?_⟩
        obtain ⟨v,hv⟩ := hx
        exact ⟨v,hv.symm⟩
    have nm : ∀ x, isNorm S.grpE S.σE x ↔ x ∈ (N a).range :=
      fun x => exists_congr fun _ => eq_comm
    have H := idx _ hh (N a).ker (D a).range (fun _ => Iff.rfl)
      (fun _ => exists_congr fun _ => eq_comm)
    have K := idx _ hk U (N a).range un nm
    have R := idx _ hr (fixG d) (((fixG b).map p).map j) (fun _ => Iff.rfl) (by
      intro x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨v,hv,rfl⟩)
    have hA := snake i p ii S.πP_surj xp a b c li lp vb
    have hB := snake j z ij S.πC_surj xz c d e lj lz vd
    have hC := connect i p ii S.πP_surj xp (N a) (N b) (N c) (nc li) (nc lp)
    have hR : h1 * ((fixG c).map j).relIndex (fixG d) = r := by
      rw [← H, ← hA, ← Subgroup.relIndex_map_map_of_injective _ _ ij,
        Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono (push lp)) (push lj), R]
    have hF : ((fixG c).map j).relIndex (fixG d) * k = fixedCount S.σC := by
      have hj : (fixG c).map j = (⊥ : Subgroup (Fin h)).comap z ⊓ fixG d := by
        rw [← pull ij lj, Subgroup.map_comap_eq, ← xz, MonoidHom.comap_bot]
      rw [← K, ← hC, ← vb]
      have hm : (D b).range.map p = (D c).range := by
        ext x
        constructor
        · rintro ⟨_,⟨v,rfl⟩,rfl⟩
          exact ⟨_,(dc lp v).symm⟩
        · rintro ⟨v,rfl⟩
          obtain ⟨y,rfl⟩ := S.πP_surj v
          exact ⟨_,⟨y,rfl⟩,dc lp y⟩
      rw [hm, ← hB, hj, Subgroup.inf_relIndex_right, Subgroup.relIndex_comap,
        Subgroup.relIndex_mul_relIndex _ _ _ bot_le (push lz), Subgroup.relIndex_bot_left, fc]
    have main : fixedCount S.σC * h1 = r * k := by
      rw [← hF, ← hR]
      ac_rfl
    refine ⟨main, ?_⟩
    intro n t s pos rt hn hu hs npos
    let Q := (fixG a).map (N a)
    have sqr : ∀ x, isFixedSquare S.grpE S.σE x ↔ x ∈ Q := by
      intro x
      have he : ∀ v ∈ fixG a, N a v = S.grpE.mul v v := by
        intro v hv
        change v * a v = v * v
        rw [show a v = v from hv]
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,hv,he v hv⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,hv,he v hv⟩
    have nu : (N a).range ≤ U := by
      rintro _ ⟨v,rfl⟩
      exact ⟨_,(nc li v).symm⟩
    have qu : Q ≤ U := by
      rintro _ ⟨v,_,rfl⟩
      exact nu ⟨v,rfl⟩
    have T := idx _ hu (fixG a) U (fun _ => Iff.rfl) un
    have m1 := Subgroup.relIndex_mul_relIndex _ _ _ nu uf
    have m2 := Subgroup.relIndex_mul_relIndex _ _ _ qu uf
    rw [K,T,idx _ hn (fixG a) (N a).range (fun _ => Iff.rfl) nm] at m1
    rw [T,idx _ hs (fixG a) Q (fun _ => Iff.rfl) sqr] at m2
    obtain ⟨eq,high,low⟩ := arith main pos rt m1 m2 npos
    have crit : h % 2 = 0 ↔ fixedCount S.σC % 2 = 0 := by
      rw [(first h S.grpC S.σC).1]
    have low' : t = 1 → (h % 2 = 0 ↔ ∃ u, isUnitFieldNorm S u ∧
        ¬ isFixedSquare S.grpE S.σE u) := by
      intro ht
      rw [crit, low ht, Ne, Subgroup.relIndex_eq_one]
      simp_rw [un, sqr]
      exact not_forall.trans (exists_congr fun _ => _root_.not_imp)
    refine ⟨eq, fun ht => crit.mpr (high ht), low', ?_⟩
    intro _ ht he
    by_cases h2 : 2 ≤ t
    · exact iff_of_true (crit.mpr (high h2)) h2
    rw [low' (by omega)]
    exact iff_of_false (fun ⟨x,hx,hx'⟩ => hx' ((he x).mp hx)) h2

  · refine ⟨cm, ?_, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
      ⟨by decide, 0, 1, by decide⟩, ?_⟩
    · intro s e
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨false,e/2,rfl,by omega⟩
      · rintro ⟨b,k,rfl,rfl⟩
        exact ⟨by cases b <;> rfl,by omega⟩
    · intro x
      have := residues x
      omega
    · intro x
      rw [Int.sub_emod, Int.sub_emod (x*x), Int.mul_emod]
      have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases h with h|h|h <;> rw [h] <;> decide
    · intro d hd
      constructor
      · rintro ⟨x,h⟩
        have := residues x
        omega
      · intro h
        exact ⟨1,by omega⟩
