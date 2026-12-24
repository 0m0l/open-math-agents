import OMAStatements.S_mo_25771
import Mathlib

open OMA.S_mo_25771 Module
namespace Strings
noncomputable section
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]
  {E : V →ₗ[K] V} {d : I → ℕ} {e : I → Option I} {b : Basis I K V}

def Sep (E : V →ₗ[K] V) (v : I → V) (d : I → ℕ) :=
  ∀ x, ∃ f : V →ₗ[K] K, f ((E ^ d x) (v x)) ≠ 0 ∧
    ∀ y, d y ≤ d x → y ≠ x → f ((E ^ d x) (v y)) = 0

lemma kill {v : V} {n m : ℕ} (h : (E ^ n) v = 0) (l : n ≤ m) :
    (E ^ m) v = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

lemma sep (h : IsPerfectBasis E b d e) : Sep E b d := by
  classical
  have low (n : ℕ) : Submodule.span K (b '' {z | d z < n}) ≤ LinearMap.ker (E ^ n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact kill (h.1 z) (Nat.succ_le_of_lt hz)
  have step (x : I) (n : ℕ) (hx : d x = n+1) :
      ∃ y c, e x = some y ∧ d y = n ∧ c ≠ (0 : K) ∧
        (E ^ (n+1)) (b x) = c • (E ^ n) (b y) := by
    cases he : e x with
    | none => have := (h.2.1 x).mp he; omega
    | some y =>
      obtain ⟨hy,c,hc,hm⟩ := h.2.2.1 x y he
      have hy' : d y = n := by omega
      rw [hy'] at hm
      have hh := LinearMap.mem_ker.mp (low n hm)
      rw [map_sub,map_smul,sub_eq_zero] at hh
      exact ⟨y,c,rfl,hy',hc,by rw [pow_succ, Module.End.mul_apply,hh]⟩
  intro x
  induction hx : d x generalizing x with
  | zero =>
    refine ⟨b.coord x, by simp, ?_⟩
    intro y _ hy
    simp [Ne.symm hy]
  | succ n ih =>
    obtain ⟨z,c,hz,hd,hc,eq⟩ := step x n hx
    obtain ⟨f,hf,hg⟩ := ih z hd
    refine ⟨f,by rw [eq,map_smul,smul_eq_mul]; exact mul_ne_zero hc hf,?_⟩
    intro y hy hn
    by_cases he : d y = n+1
    · obtain ⟨w,a,hw,ha,_,eq'⟩ := step y n he
      have ne : w ≠ z := by
        rintro rfl
        exact hn (h.2.2.2 _ _ _ hw hz)
      rw [eq',map_smul,hg w ha.le ne,smul_zero]
    rw [kill (h.1 y) (by omega : d y + 1 ≤ n+1),map_zero]

lemma bound [Fintype I] {v : I → V} (h : Sep E v d) (c : I → K) (k : ℕ)
    (hz : (E ^ k) (∑ i, c i • v i) = 0) (i : I) (hi : c i ≠ 0) : d i < k := by
  classical
  let s := Finset.univ.filter fun j => c j ≠ 0
  have hs : ∀ j, j ∈ s ↔ c j ≠ 0 := by simp [s]
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s d ⟨i,(hs i).mpr hi⟩
  by_contra! hn
  obtain ⟨f,hf,hg⟩ := h x
  have hh := congrArg f (kill hz (hn.trans (hm i ((hs i).mpr hi))))
  rw [map_zero,map_sum,map_sum,Finset.sum_eq_single x] at hh
  · rw [map_smul,map_smul,smul_eq_mul] at hh
    exact mul_ne_zero ((hs x).mp hx) hf hh
  · intro j _ hj
    by_cases hc : c j = 0
    · simp [hc]
    rw [map_smul,map_smul,hg j (hm j ((hs j).mpr hc)) hj,smul_zero]
  · simp

lemma filtration [Fintype I] (h : IsPerfectBasis E b d e) (k : ℕ) :
    LinearMap.ker (E ^ k) = Submodule.span K (b '' {x | d x < k}) := by
  classical
  apply le_antisymm
  · intro v hv
    rw [b.mem_span_image]
    intro i hi
    exact bound (sep h) (b.repr v) k (by rw [b.sum_repr]; exact hv) i
      (Finsupp.mem_support_iff.mp hi)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact kill (h.1 i) (Nat.succ_le_of_lt hi)

abbrev L (d : I → ℕ) (n : ℕ) := {i // d i = n}

lemma arrow (h : IsPerfectBasis E b d e) (n : ℕ) :
    ∃ a : L d (n+1) ↪ L d n, ∀ x, e x.val = some (a x).val := by
  have hh (x : L d (n+1)) : ∃ y : L d n, e x.val = some y.val := by
    cases he : e x.val with
    | none => have := (h.2.1 _).mp he; have := x.property; omega
    | some y =>
      have hy := (h.2.2.1 _ _ he).1
      have := x.property
      exact ⟨⟨y,by omega⟩,rfl⟩
  choose a ha using hh
  exact ⟨⟨a, fun x y eq => Subtype.ext (h.2.2.2 _ _ _ (ha x) (by rw [ha,eq]))⟩,ha⟩

lemma extend {A B C : Type} [Fintype A] [Fintype B] (f : A ↪ B) (g : A ↪ C) (t : B ≃ C) :
    ∃ u : B ≃ C, ∀ x, u (f x) = g x := by
  classical
  let j := g.trans t.symm.toEmbedding
  let r := f.toEquivRange.symm.trans j.toEquivRange
  refine ⟨r.extendSubtype.trans t,fun x => ?_⟩
  rw [Equiv.trans_apply,Equiv.extendSubtype_apply_of_mem r _ (Set.mem_range_self x)]
  change t (j (f.toEquivRange.symm (f.toEquivRange x))) = _
  rw [Equiv.symm_apply_apply]
  exact t.apply_symm_apply _

variable [Fintype I] [Fintype J] {b' : Basis J K V} {d' : J → ℕ} {e' : J → Option J}

lemma count (h : IsPerfectBasis E b d e) (n : ℕ) :
    finrank K (LinearMap.ker (E ^ n)) = (Finset.univ.filter fun i => d i < n).card := by
  rw [filtration h, ← Fintype.card_subtype]
  rw [← Set.range_domRestrict]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

lemma diff (d : I → ℕ) (n : ℕ) :
    (Finset.univ.filter fun i => d i < n).card +
    (Finset.univ.filter fun i => d i = n).card =
    (Finset.univ.filter fun i => d i < n+1).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext
    simp
    omega
  · simp [Finset.disjoint_left]
    intros
    omega

lemma iso (h : IsPerfectBasis E b d e) (h' : IsPerfectBasis E b' d' e')
    (hc : ∀ n, Fintype.card (L d n) = Fintype.card (L d' n)) :
    ∃ ψ : I ≃ J, (∀ x, d' (ψ x) = d x) ∧ (∀ x, e' (ψ x) = (e x).map ψ) := by
  classical
  choose a ha using arrow h
  choose g hg using arrow h'
  let T := ∀ n, L d n ≃ L d' n
  let t : T := fun n => Fintype.equivOfCardEq (hc n)
  let rec aux (n : ℕ) : ∃ F : T, ∀ k ≥ n, ∀ x, F k (a k x) = g k (F (k+1) x) := by
    by_cases hn : Finset.univ.sup d ≤ n
    · refine ⟨t, fun k hk x => ?_⟩
      have := Finset.le_sup (f := d) (Finset.mem_univ x.val)
      have := x.property
      omega
    obtain ⟨F,hF⟩ := aux (n+1)
    obtain ⟨u,hu⟩ := extend (a n) ((F (n+1)).toEmbedding.trans (g n)) (t n)
    refine ⟨Function.update F n u,fun k hk x => ?_⟩
    rw [Function.update_of_ne (by omega : k+1 ≠ n)]
    rcases hk.eq_or_lt with rfl|hl
    · rw [Function.update_self]
      exact hu x
    rw [Function.update_of_ne hl.ne']
    exact hF k hl x
  termination_by Finset.univ.sup d - n
  obtain ⟨F,hF⟩ := aux 0
  let ψ := (Equiv.sigmaFiberEquiv d).symm.trans
    ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv d'))
  have app (n) (x : L d n) : ψ x.val = (F n x).val := by
    change (F (d x.val) ⟨x.val,rfl⟩).val = _
    rcases x with ⟨x,rfl⟩
    rfl
  refine ⟨ψ,fun x => (F _ ⟨x,rfl⟩).property,fun x => ?_⟩
  cases hx : d x with
  | zero =>
    rw [(h.2.1 x).mpr hx]
    exact (h'.2.1 _).mpr ((F _ ⟨x,rfl⟩).property.trans hx)
  | succ n =>
    let z : L d (n+1) := ⟨x,hx⟩
    change e' (ψ z.val) = (e z.val).map ψ
    rw [app _ z,hg,ha,Option.map_some,app,hF n (Nat.zero_le _)]

omit [Fintype I] [Fintype J] in
lemma tensorCrystal {f : I → ℕ} {g : J → ℕ}
    (h : IsCrystal d f e) (l : IsCrystal d' g e') :
    IsCrystal (tensorCrystalEps d f d') (tensorCrystalPhi f d' g)
      (tensorCrystalETilde f d' e e') := by
  obtain ⟨h0,h1,h2⟩ := h
  obtain ⟨l0,l1,l2⟩ := l
  unfold IsCrystal tensorCrystalEps tensorCrystalPhi tensorCrystalETilde
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩
    simp only
    split <;> simp [h0,l0] <;> omega
  · rintro ⟨x,y⟩ z
    simp only
    split
    · cases hx : e x with
      | none => simp
      | some a =>
        have := h1 _ _ hx
        simp only [Option.map_some,Option.some.injEq]
        rintro rfl
        dsimp
        omega
    · cases hy : e' y with
      | none => simp
      | some a =>
        have := l1 _ _ hy
        simp only [Option.map_some,Option.some.injEq]
        rintro rfl
        dsimp
        omega
  · rintro ⟨x,y⟩ ⟨u,v⟩ ⟨s,t⟩
    simp only [Prod.mk.injEq]
    split <;> split <;> simp [Option.map_eq_some_iff] <;> grind

omit [Fintype I] in
lemma unitStep (h : IsPerfectBasis E b d e) (x : I) (hx : d x = 1) :
    ∃ y c, e x = some y ∧ d y = 0 ∧ c ≠ (0 : K) ∧ E (b x) = c • b y := by
  cases he : e x with
  | none => have := (h.2.1 _).mp he; omega
  | some y =>
    obtain ⟨hy,c,hc,hm⟩ := h.2.2.1 _ _ he
    have hh : d y = 0 := by omega
    simp [hh] at hm
    exact ⟨y,c,rfl,hh,hc,sub_eq_zero.mp hm⟩

omit [Fintype I] in
lemma bottom (h : IsPerfectBasis E b d e) {x : I} (hx : d x = 0) : E (b x) = 0 := by
  simpa [hx] using h.1 x

omit [Fintype I] in
lemma forced (h : IsPerfectBasis E b d e) {x y : I} {c : K}
    (hc : c ≠ 0) (hx : E (b x) = c • b y) (hy : E (b y) = 0) : e x = some y := by
  classical
  have hn : d x ≠ 0 := fun hz => (smul_ne_zero hc (b.ne_zero y)) (hx.symm.trans (bottom h hz))
  have hz : (E ^ 2) (b x) = 0 := by rw [pow_two,Module.End.mul_apply,hx,map_smul,hy,smul_zero]
  have hl : d x < 2 := by
    by_contra! hh
    obtain ⟨f,hf,_⟩ := sep h x
    exact hf (by rw [kill hz hh,map_zero])
  obtain ⟨z,a,he,_,_,ha⟩ := unitStep h x (by omega)
  have hyz : y = z := by
    by_contra ne
    have := congrArg (b.coord y) (hx.symm.trans ha)
    simp [ne,hc] at this
  rwa [hyz]

lemma standard (p : ℕ) (K : Type) [Field K] :
    IsCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p) ∧
    IsPerfectBasis (sl2RaiseOp p K) (Pi.basisFun K (Fin (p+1))) (sl2Eps p) (sl2ETilde p) := by
  have h : IsCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p) := by
    unfold IsCrystal sl2Eps sl2Phi sl2ETilde
    refine ⟨?_,?_,?_⟩
    · intro x; split <;> grind
    · intro x y; split <;> simp
      rintro rfl
      dsimp
      omega
    · intro x y z; split <;> split <;> simp <;> grind [Fin.ext_iff]
  let B := Pi.basisFun K (Fin (p+1))
  let A := sl2RaiseOp p K
  have step (x y : Fin (p+1)) (he : sl2ETilde p x = some y) : A (B x) = B y := by
    have hd := (h.2.1 x y he).1
    unfold sl2Eps at hd
    ext i
    simp [A,B,sl2RaiseOp,Pi.single_apply,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  refine ⟨h,?_,h.1,fun x y he => ⟨(h.2.1 x y he).1,1,one_ne_zero,?_⟩,h.2.2⟩
  · intro x
    change (A ^ (sl2Eps p x + 1)) (B x) = 0
    induction hx : sl2Eps p x generalizing x with
    | zero =>
      unfold sl2Eps at hx
      rw [zero_add,pow_one]
      ext i
      simp [A,B,sl2RaiseOp,Pi.single_apply,Fin.ext_iff]
      omega
    | succ n ih =>
      cases he : sl2ETilde p x with
      | none => have := (h.1 x).mp he; omega
      | some y =>
        rw [pow_succ,Module.End.mul_apply,step _ _ he]
        exact ih y (by have := (h.2.1 _ _ he).1; omega)
  · change A (B x) - (1 : K) • B y ∈ _
    rw [step _ _ he,one_smul,sub_self]
    exact Submodule.zero_mem _

open TensorProduct
abbrev U (p : ℕ) (K : Type) := Fin (p+1) → K
abbrev M (p q : ℕ) (K : Type) [Field K] := TensorProduct K (U p K) (U q K)
variable {p q : ℕ}
def F (p : ℕ) (K : Type) [Field K] : U p K →ₗ[K] U p K where
  toFun v i := if h : 0 < i.val then
    (i.val : K) * (p + 1 - (i.val : K)) * v ⟨i.val-1,by omega⟩ else 0
  map_add' v w := by ext; simp [mul_add]; split <;> simp
  map_smul' c v := by ext; simp; split <;> ring

def H (p : ℕ) (K : Type) [Field K] : U p K →ₗ[K] U p K where
  toFun v i := ((p : K) - 2*i.val) * v i
  map_add' v w := by ext; simp [mul_add]
  map_smul' c v := by ext; simp; ring

lemma ef (v : U p K) :
    sl2RaiseOp p K (F p K v) = F p K (sl2RaiseOp p K v) + H p K v := by
  ext i
  simp only [sl2RaiseOp,F,H,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
  have back (h : i.val-1+1 < p+1) (l : 0 < i.val) :
      (⟨i.val-1+1,h⟩ : Fin (p+1)) = i := Fin.ext (by dsimp; omega)
  split_ifs <;> try omega
  all_goals
    try simp only [Nat.succ_sub_one, Nat.cast_add,Nat.cast_one,Fin.eta]
    try rw [back _ (by omega)]
    try simp only [show i.val = p by omega]
    try simp only [show p = 0 by omega]
    try simp only [show i.val = 0 by omega]
    push_cast
    ring

lemma hf (v : U p K) : H p K (F p K v) = F p K (H p K v) - (2 : K) • F p K v := by
  ext i
  simp [H,F]
  split
  · rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]; ring
  · simp

abbrev A (p q : ℕ) (K : Type) [Field K] := tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K)
abbrev B (p q : ℕ) (K : Type) [Field K] := tensorLieAction (F p K) (F q K)
abbrev D (p q : ℕ) (K : Type) [Field K] := tensorLieAction (H p K) (H q K)

lemma ab (v : M p q K) :
    A p q K (B p q K v) = B p q K (A p q K v) + D p q K v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]; abel
  | tmul x y =>
    simp [A,B,D,tensorLieAction,ef,add_tmul,tmul_add]
    <;> abel

lemma db (v : M p q K) :
    D p q K (B p q K v) = B p q K (D p q K v) - (2 : K) • B p q K v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,smul_add]; abel
  | tmul x y =>
    simp only [B,D,tensorLieAction,LinearMap.add_apply,map_add,map_tmul,LinearMap.id_apply,
      hf,sub_tmul,tmul_sub,smul_tmul',tmul_smul,smul_add]
    abel

abbrev base (p : ℕ) (K : Type) [Field K] := Pi.basisFun K (Fin (p+1))
abbrev grid (p q : ℕ) (K : Type) [Field K] := (base p K).tensorProduct (base q K)
def delta (p : ℕ) (K : Type) [Field K] (n : ℕ) : U p K :=
  fun i => if i.val = n then 1 else 0

lemma shift (n : ℕ) (hn : n < p) :
    sl2RaiseOp p K (delta p K (n+1)) = delta p K n := by
  ext i
  simp [sl2RaiseOp,delta]
  omega

lemma shift0 : sl2RaiseOp p K (delta p K 0) = 0 := by
  ext i
  simp [sl2RaiseOp,delta]

lemma diag (n : ℕ) : H p K (delta p K n) = ((p : K) - 2*n) • delta p K n := by
  ext i
  simp [H,delta]
  split <;> simp_all

set_option maxHeartbeats 600000 in
lemma primitive (r : ℕ) (hp : r ≤ p) (hq : r ≤ q) :
    ∃ v : M p q K, A p q K v = 0 ∧ D p q K v = ((p : K)+q-2*r) • v ∧
      ∀ t : Fin (q+1), (grid p q K).coord (0,t) v = if t.val = r then 1 else 0 := by
  classical
  let w (i j : ℕ) := delta p K i ⊗ₜ[K] delta q K j
  have co (i j : ℕ) (hi : i ≤ p) (hj : j ≤ q) (t : Fin (q+1)) :
      (grid p q K).coord (0,t) (w i j) = if i = 0 ∧ t.val = j then 1 else 0 := by
    rw [Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply]
    simp [base,delta,eq_comm]
    <;> split_ifs <;> simp_all
  have dw (i j : ℕ) (h : i+j=r) :
      D p q K (w i j) = ((p : K)+q-2*r) • w i j := by
    subst r
    simp only [w,D,tensorLieAction,LinearMap.add_apply,map_tmul,LinearMap.id_apply,
      diag,← smul_tmul',tmul_smul,← add_smul]
    congr 1
    push_cast
    ring
  have aux (i j : ℕ) (h : i+j=r) :
      ∃ v : M p q K, ∃ c : K, A p q K v = c • (delta p K i ⊗ₜ[K] sl2RaiseOp q K (delta q K j)) ∧
        D p q K v = ((p : K)+q-2*r) • v ∧
        ∀ t : Fin (q+1), (grid p q K).coord (0,t) v = if t.val = r then 1 else 0 := by
    induction i generalizing j with
    | zero =>
      refine ⟨w 0 j,1,?_,dw _ _ h,fun t => ?_⟩
      · simp [w,A,tensorLieAction,shift0]
      rw [co _ _ (by omega) (by omega)]
      simp [show j = r by omega]
    | succ i ih =>
      obtain ⟨v,c,ha,hd,hc⟩ := ih (j+1) (by omega)
      rw [shift j (by omega)] at ha
      refine ⟨v - c • w (i+1) j,-c,?_,?_,fun t => ?_⟩
      · rw [map_sub,map_smul,ha]
        simp only [w,A,tensorLieAction,LinearMap.add_apply,map_tmul,LinearMap.id_apply,
          shift i (by omega : i < p),smul_add]
        module
      · rw [map_sub,map_smul,hd,dw _ _ h,smul_sub,smul_comm c]
      rw [map_sub,map_smul,hc,co _ _ (by omega) (by omega)]
      simp
  obtain ⟨v,c,ha,hd,hc⟩ := aux r 0 rfl
  exact ⟨v,by simpa [shift0] using ha,hd,hc⟩

lemma ladder {v : M p q K} {l : K} (ha : A p q K v = 0) (hd : D p q K v = l • v)
    (n : ℕ) :
    D p q K ((B p q K ^ n) v) = (l - 2*n) • (B p q K ^ n) v ∧
    A p q K ((B p q K ^ (n+1)) v) =
      (((n : K)+1)*(l-n)) • (B p q K ^ n) v := by
  induction n with
  | zero => simp [ab,ha,hd]
  | succ n ih =>
    have hh : D p q K ((B p q K ^ (n+1)) v) =
        (l - 2*((n+1 : ℕ) : K)) • (B p q K ^ (n+1)) v := by
      rw [pow_succ',Module.End.mul_apply,db,ih.1,map_smul]
      push_cast
      module
    refine ⟨hh,?_⟩
    rw [pow_succ' _ (n+1),Module.End.mul_apply,ab,hh,ih.2,map_smul,
      ← Module.End.mul_apply,← pow_succ',← add_smul]
    congr 1
    push_cast
    ring

lemma coeff [CharZero K] (r n : ℕ) (h : n+1+2*r ≤ p+q) :
    (((n : K)+1)*(((p : K)+q-2*r)-n)) ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero n
  apply sub_ne_zero.mpr
  intro he
  have hh : (p : K)+q = n + 2*(r : K) := sub_eq_iff_eq_add.mp he
  have : p+q = n + 2*r := by exact_mod_cast hh
  omega

lemma reach [CharZero K] {v : M p q K} {r : ℕ} (ha : A p q K v = 0)
    (hd : D p q K v = ((p : K)+q-2*r) • v) (n : ℕ) (hn : n+2*r ≤ p+q) :
    ∃ c : K, c ≠ 0 ∧ (A p q K ^ n) ((B p q K ^ n) v) = c • v := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,eq⟩ := ih (by omega)
    rw [pow_succ (A p q K),Module.End.mul_apply,(ladder ha hd n).2,map_smul,eq,smul_smul]
    exact ⟨_,mul_ne_zero (coeff r n hn) hc,rfl⟩

abbrev P (p q : ℕ) := Fin (p+1) × Fin (q+1)
abbrev depth (p q : ℕ) := tensorCrystalEps (sl2Eps p) (sl2Phi p) (sl2Eps q)
abbrev up (p q : ℕ) := tensorCrystalETilde (sl2Phi p) (sl2Eps q) (sl2ETilde p) (sl2ETilde q)
def tag (x : P p q) : Fin (min p q + 1) :=
  ⟨min x.2.val (p-x.1.val),by omega⟩

lemma capacity (x : P p q) : depth p q x + 2*(tag x).val ≤ p+q := by
  simp only [depth,tensorCrystalEps,sl2Eps,sl2Phi,tag]
  omega

lemma unique (x y : P p q) (h : depth p q x = depth p q y) (l : tag x = tag y) : x = y := by
  simp only [depth,tensorCrystalEps,sl2Eps,sl2Phi,tag,Fin.ext_iff] at h l
  ext <;> omega

lemma same (x y : P p q) (h : up p q x = some y) : tag x = tag y := by
  unfold up tensorCrystalETilde sl2Phi sl2Eps sl2ETilde at h
  split_ifs at h <;> simp at h <;> subst y <;> apply Fin.ext <;> simp only [tag] <;> omega

set_option maxHeartbeats 800000 in
lemma build (p q : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ u : Basis (P p q) K (M p q K), IsPerfectBasis (A p q K) u (depth p q) (up p q) := by
  classical
  have hc := tensorCrystal (standard p K).1 (standard q K).1
  have prim (t : Fin (min p q + 1)) := primitive (K := K) (p := p) (q := q)
    t.val (by omega) (by omega)
  choose v hv using prim
  let w (x : P p q) := (B p q K ^ depth p q x) (v (tag x))
  have top (x : P p q) : ∃ c : K, c ≠ 0 ∧
      (A p q K ^ depth p q x) (w x) = c • v (tag x) :=
    reach (hv _).1 (hv _).2.1 _ (capacity x)
  have zero (x : P p q) : (A p q K ^ (depth p q x + 1)) (w x) = 0 := by
    obtain ⟨c,_,he⟩ := top x
    rw [pow_succ',Module.End.mul_apply,he,map_smul,(hv _).1,smul_zero]
  have hs : Sep (A p q K) w (depth p q) := by
    intro x
    let t : Fin (q+1) := ⟨(tag x).val,by have := (tag x).isLt; omega⟩
    refine ⟨(grid p q K).coord (0,t),?_,?_⟩
    · obtain ⟨c,hc,he⟩ := top x
      rw [he,map_smul,(hv _).2.2,if_pos (show t.val = (tag x).val from rfl),smul_eq_mul,mul_one]
      exact hc
    intro y hy hn
    rcases hy.eq_or_lt with he|hl
    · have hne : t.val ≠ (tag y).val := fun hh => hn (unique _ _ he (Fin.ext hh.symm))
      obtain ⟨c,_,eq⟩ := top y
      rw [← he,eq,map_smul,(hv _).2.2,if_neg hne,smul_zero]
    rw [kill (zero y) hl,map_zero]
  have li : LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h x
    by_contra hn
    exact Nat.not_lt_zero _ (bound hs c 0 (by simpa using h) x hn)
  have card := (finrank_eq_card_basis (grid p q K)).symm
  let u := basisOfLinearIndependentOfCardEqFinrank li card
  have hu : ⇑u = w := coe_basisOfLinearIndependentOfCardEqFinrank li card
  refine ⟨u,?_,hc.1,?_,hc.2.2⟩
  · rw [hu]
    exact zero
  intro x y he
  have hd : depth p q y + 1 = depth p q x := (hc.2.1 _ _ he).1
  have cap := capacity x
  rw [← hd,same _ _ he] at cap
  refine ⟨hd,_,coeff (K := K) _ _ cap,?_⟩
  rw [hu]
  unfold w
  rw [← hd,same _ _ he,(ladder (hv _).1 (hv _).2.1 _).2,sub_self]
  exact Submodule.zero_mem _

end
end Strings

open Strings TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_25771.main := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro K _ V _ _ E I J _ _ b d e b' d' e' h h'
    have hc (n : ℕ) : (Finset.univ.filter fun i => d i = n).card =
        (Finset.univ.filter fun j => d' j = n).card := by
      have hh (k : ℕ) := (count h k).symm.trans (count h' k)
      have := diff d n
      have := diff d' n
      have := hh n
      have := hh (n+1)
      omega
    refine ⟨filtration h,hc,iso h h' (fun n => ?_)⟩
    unfold L
    rw [Fintype.card_subtype,Fintype.card_subtype,hc]
  · intro K _ V W _ _ _ _ E G I J b d e b' d' e' h h'
    rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨f,g,hg⟩
    obtain ⟨s,c,_,hs,hc,he⟩ := unitStep h x hx
    obtain ⟨t,a,_,ht,ha,hl⟩ := unitStep h' y hy
    have hz : tensorLieAction E G (b.tensorProduct b' (s,t)) = 0 := by
      simp [tensorLieAction,bottom h hs,bottom h' ht]
    have h1 : g (x,t) = some (s,t) := by
      apply forced hg hc _ hz
      simp [tensorLieAction,he,bottom h' ht,smul_tmul']
    have h2 : g (s,y) = some (s,t) := by
      apply forced hg ha _ hz
      simp [tensorLieAction,hl,bottom h hs,tmul_smul]
    have eq : x = s := congrArg Prod.fst (hg.2.2.2 _ _ _ h1 h2)
    exact Nat.one_ne_zero (hx.symm.trans ((congrArg d eq).trans hs))
  · intro I J d f e d' g e' h h'
    exact tensorCrystal h h'
  · intro p q K _ _
    exact ⟨(standard p K).1,(standard p K).2,build p q K⟩
