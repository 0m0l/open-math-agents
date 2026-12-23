import OMAStatements.S_mo_282620
import Mathlib

-- Problem: mo-282620
-- Upstream: https://mathoverflow.net/questions/282620
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_282620
namespace OMA.Aux_mo_282620

local instance ag (A : AbGrpData) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  {
    add := A.add
    neg := A.neg
    zero := A.zero
    add_assoc := A.add_assoc
    add_comm := A.add_comm
    zero_add := A.zero_add
    add_zero x := (A.add_comm _ _).trans (A.zero_add x)
    neg_add_cancel := A.neg_add
    nsmul := nsmulRec
    zsmul := zsmulRec }

lemma zs (A : AbGrpData) (n : ℤ) (x : A.Carrier) : A.zsmul n x = n • x := by
  have hn (k : ℕ) : A.nsmul k x = k • x := by
    induction k with
    | zero => exact (zero_smul ℕ x).symm
    | succ k ih =>
      rw [AbGrpData.nsmul, ih, succ_nsmul']
      rfl
  cases n with
  | ofNat k => simpa [AbGrpData.zsmul] using hn k
  | negSucc k =>
    rw [AbGrpData.zsmul, hn, Int.negSucc_eq, neg_smul, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, natCast_zsmul]
    rfl

variable {E : UnramExtData} {Y : ZGammaLattice E.Γ}

def basisV {n : ℕ} (j : Fin n) : Fin n → ℤ := fun i => if i.val = j.val then 1 else 0

lemma expandV (g : E.Γ.Carrier) (v : Fin Y.rank → ℤ) (i : Fin Y.rank) :
    Y.act g v i = ∑ j, Y.act g (basisV j) i * v j := by
  let F : (Fin Y.rank → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun u => Y.act g u i) (fun u w => congrFun (Y.act_add g u w) i)
  have he : v = ∑ j, v j • basisV j := by
    funext k
    simp [Finset.sum_apply, basisV, ← Fin.ext_iff]
  change F v = _
  conv => lhs; rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, smul_eq_mul, mul_comm]
  rfl

def vh (E : UnramExtData) : E.Lmul.Carrier →+ ℤ := AddMonoidHom.mk' E.val E.val_add
def liftH (E : UnramExtData) : ℤ →+ E.Lmul.Carrier :=
  AddMonoidHom.mk' (fun n : ℤ => n • E.varpi) (fun _ _ => add_smul _ _ _)

lemma splitH (n : ℤ) : vh E (liftH E n) = n := by
  change vh E (n • E.varpi) = n
  rw [map_zsmul, smul_eq_mul, show vh E E.varpi = 1 from E.val_varpi, mul_one]

lemma fixedH (g : E.Γ.Carrier) (n : ℤ) : E.act g (liftH E n) = liftH E n := by
  let F : E.Lmul.Carrier →+ E.Lmul.Carrier := AddMonoidHom.mk' (E.act g) (E.act_add g)
  change F (n • E.varpi) = n • E.varpi
  rw [map_zsmul, show F E.varpi = E.varpi from E.act_varpi g]

lemma tensorSum (g : E.Γ.Carrier) (f : Fin Y.rank → E.Lmul.Carrier) (i : Fin Y.rank) :
    tensorAct Y E.Lmul E.act g f i =
      ∑ j, Y.act g (basisV j) i • E.act g (f j) := by
  rw [Finset.sum_fin_eq_sum_range]
  unfold tensorAct
  suffices ∀ n : ℕ, tensorAct.sumRec Y E.Lmul E.act g f i n =
      ∑ k ∈ Finset.range n, if h : k < Y.rank then
        Y.act g (basisV ⟨k,h⟩) i • E.act g (f ⟨k,h⟩) else 0 from this _
  intro n
  induction n with
  | zero => simp [tensorAct.sumRec]; rfl
  | succ k ih =>
    rw [tensorAct.sumRec, Finset.sum_range_succ, ih, add_comm]
    split
    · dsimp only; rw [zs]; rfl
    · simp

def projectV (x : TorusKPoints E Y) : NeronComponentGroup Y where
  vec i := vh E (x.coords i)
  galois_inv g := by
    funext i
    rw [expandV (E := E) (Y := Y)]
    have h := congrArg (vh E) (congrFun (x.galois_inv g) i)
    rw [tensorSum, map_sum] at h
    simpa only [map_zsmul, smul_eq_mul, show ∀ a, vh E (E.act g a) = vh E a from E.val_act g] using h

lemma ontoV (c : NeronComponentGroup Y) : ∃ x : TorusKPoints E Y, projectV x = c := by
  refine ⟨⟨fun i => liftH E (c.vec i), ?_⟩, ?_⟩
  · intro g
    funext i
    rw [tensorSum]
    have h := congrArg (liftH E) (congrFun (c.galois_inv g) i)
    rw [expandV (E := E) (Y := Y), map_sum] at h
    simp only [fixedH]
    simpa only [← smul_eq_mul, map_zsmul] using h
  · cases c
    simp [projectV, splitH]

lemma kerV (x : TorusKPoints E Y) :
    (projectV x).vec = (fun _ => 0) ↔ ∃ u : IntegralTorusPoints E Y, u.toK = x :=
  ⟨fun h => ⟨⟨x, fun i => congrFun h i⟩, rfl⟩, by
    rintro ⟨u, rfl⟩
    exact funext u.is_unit⟩

def swapV (x : Fin 2 → ℤ) := fun i : Fin 2 => x i.rev

def outerA : PinnedAut a2PinnedRootDatum where
  actX := swapV
  invX := swapV
  actY := swapV
  invY := swapV
  permR := (![1,0,2,4,3,5] : Fin 6 → Fin 6)
  actX_zero := rfl
  actX_add _ _ := rfl
  actY_zero := rfl
  actY_add _ _ := rfl
  left_invX v := by funext i; exact congrArg v (Fin.rev_rev i)
  right_invX v := by funext i; exact congrArg v (Fin.rev_rev i)
  left_invY v := by funext i; exact congrArg v (Fin.rev_rev i)
  right_invY v := by funext i; exact congrArg v (Fin.rev_rev i)
  preserves_pairing x y := by
    change Fin 2 → ℤ at x y
    change x 0 * y 0 + (x 1 * y 1 + 0) = x 1 * y 1 + (x 0 * y 0 + 0)
    ring
  preserves_roots := by intro a; funext i; revert a i; unfold a2PinnedRootDatum; decide
  preserves_coroots := by intro a; funext i; revert a i; unfold a2PinnedRootDatum; decide
  preserves_simple := by decide

def identA : PinnedAut a2PinnedRootDatum where
  actX := id
  invX := id
  actY := id
  invY := id
  permR := id
  actX_zero := rfl
  actX_add _ _ := rfl
  actY_zero := rfl
  actY_add _ _ := rfl
  left_invX _ := rfl
  right_invX _ := rfl
  left_invY _ := rfl
  right_invY _ := rfl
  preserves_pairing _ _ := rfl
  preserves_roots _ := rfl
  preserves_coroots _ := rfl
  preserves_simple _ := rfl

def datumA : PinnedGaloisDatum z2Grp where
  datum := a2PinnedRootDatum
  rho g := Bool.rec identA outerA g
  rho_one_X _ := rfl
  rho_one_Y _ := rfl
  rho_mul_X g h v := by
    cases g <;> cases h <;> try rfl
    exact (outerA.left_invX v).symm
  rho_mul_Y g h v := by
    cases g <;> cases h <;> try rfl
    exact (outerA.left_invY v).symm

local instance cr (K : ValuedField) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

variable {K : ValuedField}
local instance nt (K : ValuedField) : Nontrivial K.Carrier := ⟨_, _, K.zero_ne_one⟩
local instance nz (K : ValuedField) : NoZeroDivisors K.Carrier where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have e : a * K.inv a = 1 := K.mul_inv_cancel _ ha
    calc
      b = a * K.inv a * b := by rw [e, one_mul]
      _ = a * b * K.inv a := by ring
      _ = 0 := by rw [h, zero_mul]

def B (K : ValuedField) (n : ℤ) (x : K.Carrier) := x = 0 ∨ n ≤ K.val x

lemma plusB {n : ℤ} {x y : K.Carrier} (hx : B K n x) (hy : B K n y) :
    B K n (x + y) := by
  by_cases a : x = 0
  · simpa [a] using hy
  by_cases b : y = 0
  · simpa [b] using hx
  by_cases c : x + y = 0
  · exact Or.inl c
  exact Or.inr ((le_min (hx.resolve_left a) (hy.resolve_left b)).trans (K.val_add_ge x y a b c))

lemma timesB {m n l : ℤ} {x y : K.Carrier} (hx : B K m x) (hy : B K n y)
    (h : m + n = l) : B K l (x * y) := by
  by_cases a : x = 0
  · exact Or.inl (by rw [a, zero_mul])
  by_cases b : y = 0
  · exact Or.inl (by rw [b, mul_zero])
  exact Or.inr (h ▸ (add_le_add (hx.resolve_left a) (hy.resolve_left b)).trans
    (K.val_mul x y a b).ge)

lemma negB {n : ℤ} {x : K.Carrier} (hx : B K n x) : B K n (-x) := by
  by_cases a : x = 0
  · exact Or.inl (by simp [a])
  exact Or.inr ((hx.resolve_left a).trans (K.val_neg x a).ge)

lemma detM (M : Mat2 K) : M.det = M.a * M.d + -(M.b * M.c) := rfl
lemma detProd (M N : Mat2 K) : (M.mul N).det = M.det * N.det := by
  rw [detM, detM, detM]
  change (M.a*N.a + M.b*N.c)*(M.c*N.b + M.d*N.d) +
    -((M.a*N.b + M.b*N.d)*(M.c*N.a + M.d*N.c)) = _
  ring

def good (n : ℤ) (M : Mat2 K) :=
  M.det = 1 ∧ B K 0 M.a ∧ B K n M.b ∧ B K (-n) M.c ∧ B K 0 M.d

lemma goodMul (n : ℤ) (M N : Mat2 K) (h : good n M) (k : good n N) : good n (M.mul N) := by
  obtain ⟨e,a,b,c,d⟩ := h
  obtain ⟨f,u,v,w,z⟩ := k
  exact ⟨by rw [detProd,e,f,one_mul],
    plusB (timesB a u rfl) (timesB b w (add_neg_cancel n)),
    plusB (timesB a v (zero_add n)) (timesB b z (add_zero n)),
    plusB (timesB c u (add_zero _)) (timesB d w (zero_add _)),
    plusB (timesB c v (neg_add_cancel n)) (timesB d z rfl)⟩

lemma scaleB {x : K.Carrier} (hx : x ≠ 0) (n m : ℤ) (h : K.val x + m = n)
    (y : K.Carrier) : B K n (x*y) ↔ B K m y := by
  by_cases a : y = 0
  · simp [a, B]
  have e : K.val (x*y) = K.val x + K.val y := K.val_mul _ _ hx a
  simp only [B, mul_ne_zero hx a, a, false_or, e, ← h, add_le_add_iff_left]

lemma piInv (K : ValuedField) : K.varpi * K.inv K.varpi = 1 :=
  K.mul_inv_cancel _ K.varpi_ne_zero

lemma invNZ (K : ValuedField) : K.inv K.varpi ≠ 0 := by
  intro h
  have e := piInv K
  rw [h, mul_zero] at e
  exact zero_ne_one e

lemma invV (K : ValuedField) : K.val (K.inv K.varpi) = -1 := by
  have h : K.val (K.varpi * K.inv K.varpi) = K.val K.varpi + K.val (K.inv K.varpi) :=
    K.val_mul _ _ K.varpi_ne_zero (invNZ K)
  rw [piInv, show K.val 1 = 0 from K.val_one, K.val_varpi] at h
  omega

lemma twist (M : Mat2 K) : isTwistedHyperspecial K M ↔ good 1 M := by
  change (M.det = 1 ∧ B K 0 M.a ∧ B K 0 (K.inv K.varpi * M.b) ∧
    B K 0 (K.varpi * M.c) ∧ B K 0 M.d) ↔ _
  rw [scaleB (K := K) (invNZ K) 0 1 (by rw [invV]; decide),
      scaleB (K := K) K.varpi_ne_zero 0 (-1) (by rw [K.val_varpi]; decide)]
  rfl

lemma unitB (K : ValuedField) : B K 0 1 := Or.inr K.val_one.ge

lemma goodId (K : ValuedField) (n : ℤ) : good n (Mat2.id K) := by
  refine ⟨?_, unitB K, Or.inl rfl, Or.inl rfl, unitB K⟩
  change (1 : K.Carrier)*1 + -(0*0) = 1
  simp

lemma diagConj (K : ValuedField) :
    ∃ P : GL2 K, ∀ M, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M) := by
  let D : Mat2 K := ⟨K.varpi,0,0,1⟩
  have hd : D.det = K.varpi := by
    change K.varpi * 1 + -(0 * 0) = K.varpi
    simp
  let P : GL2 K := ⟨D, hd.symm ▸ K.varpi_ne_zero⟩
  refine ⟨P, fun M => ?_⟩
  let N : Mat2 K := ⟨M.a,K.varpi*M.b,K.inv K.varpi*M.c,M.d⟩
  have hi : P.invMat = (⟨K.inv K.varpi,0,0,1⟩ : Mat2 K) := by
    change (⟨K.inv D.det * 1,K.inv D.det * -0,K.inv D.det * -0,K.inv D.det*K.varpi⟩ : Mat2 K) = _
    rw [hd, mul_comm _ K.varpi, piInv]
    simp
  have he : P.conj M = N := by
    unfold GL2.conj
    rw [hi]
    change (⟨(K.varpi*M.a+0*M.c)*K.inv K.varpi+(K.varpi*M.b+0*M.d)*0,
      (K.varpi*M.a+0*M.c)*0+(K.varpi*M.b+0*M.d)*1,
      (0*M.a+1*M.c)*K.inv K.varpi+(0*M.b+1*M.d)*0,
      (0*M.a+1*M.c)*0+(0*M.b+1*M.d)*1⟩ : Mat2 K) = N
    simp [N, mul_right_comm K.varpi M.a, piInv, mul_comm M.c]
  have en : N.det = M.det := by
    change M.a*M.d + -(K.varpi*M.b*(K.inv K.varpi*M.c)) = _
    rw [mul_mul_mul_comm, piInv, one_mul]
    rfl
  rw [he, twist, good, en]
  change good 0 M ↔ M.det = 1 ∧ B K 0 M.a ∧ B K 1 (K.varpi*M.b) ∧
    B K (-1) (K.inv K.varpi*M.c) ∧ B K 0 M.d
  rw [scaleB (K := K) K.varpi_ne_zero 1 0 (by rw [K.val_varpi, add_zero]),
    scaleB (K := K) (invNZ K) (-1) 0 (by rw [invV, add_zero])]
  rfl

lemma squareB {x : K.Carrier} {n m : ℤ} (h : B K n (x*x) ∨ B K n (-(x*x)))
    (e : n = 2*m - 1) : B K m x := by
  by_cases a : x = 0
  · exact Or.inl a
  have b := mul_ne_zero a a
  have c : B K n (x*x) := h.elim id fun t => by simpa using negB t
  have d := c.resolve_left b
  have f : K.val (x*x) = K.val x + K.val x := K.val_mul _ _ a a
  right
  omega

lemma obstruction (P : GL2 K) (hp : P.mat.det = K.one)
    (h : ∀ M, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M)) : False := by
  let U : Mat2 K := ⟨1,1,0,1⟩
  let L : Mat2 K := ⟨1,0,1,1⟩
  have hu : isStdHyperspecial K U := by
    refine ⟨?_, unitB K, unitB K, Or.inl rfl, unitB K⟩
    change (1 : K.Carrier)*1 + -(1*0) = 1
    simp
  have hl : isStdHyperspecial K L := by
    refine ⟨?_, unitB K, Or.inl rfl, unitB K, unitB K⟩
    change (1 : K.Carrier)*1 + -(0*1) = 1
    simp
  have tu := (twist _).mp ((h U).mp hu)
  have tl := (twist _).mp ((h L).mp hl)
  let a := P.mat.a
  let b := P.mat.b
  let c := P.mat.c
  let d := P.mat.d
  have hi : P.invMat = (⟨d,-b,-c,a⟩ : Mat2 K) := by
    have e : K.inv K.one = (1 : K.Carrier) :=
      (K.one_mul _).symm.trans (K.mul_inv_cancel _ K.zero_ne_one.symm)
    change (⟨K.inv P.mat.det*d,K.inv P.mat.det*(-b),K.inv P.mat.det*(-c),
      K.inv P.mat.det*a⟩ : Mat2 K) = _
    rw [hp,e]
    simp
  have ub : (P.conj U).b = a*a := by
    unfold GL2.conj
    rw [hi]
    change (a*1+b*0)*(-b)+(a*1+b*1)*a = _
    ring
  have uc : (P.conj U).c = -(c*c) := by
    unfold GL2.conj
    rw [hi]
    change (c*1+d*0)*d+(c*1+d*1)*(-c) = _
    ring
  have lb : (P.conj L).b = -(b*b) := by
    unfold GL2.conj
    rw [hi]
    change (a*1+b*1)*(-b)+(a*0+b*1)*a = _
    ring
  have lc : (P.conj L).c = d*d := by
    unfold GL2.conj
    rw [hi]
    change (c*1+d*1)*d+(c*0+d*1)*(-c) = _
    ring
  unfold good at tu tl
  rw [ub,uc] at tu
  rw [lb,lc] at tl
  have ha : B K 1 a := squareB (Or.inl tu.2.2.1) rfl
  have hb : B K 1 b := squareB (Or.inr tl.2.2.1) rfl
  have hc : B K 0 c := squareB (Or.inr tu.2.2.2.1) rfl
  have hd : B K 0 d := squareB (Or.inl tl.2.2.2.1) rfl
  have bad : B K 1 P.mat.det := plusB (timesB ha hd rfl) (negB (timesB hb hc rfl))
  rw [hp] at bad
  exact (by decide : ¬ (1 : ℤ) ≤ 0) ((bad.resolve_left K.zero_ne_one.symm).trans K.val_one.le)

lemma distinctM (K : ValuedField) :
    ∃ M, isTwistedHyperspecial K M ∧ ¬ isStdHyperspecial K M := by
  let M : Mat2 K := ⟨1,0,K.inv K.varpi,1⟩
  refine ⟨M, (twist M).mpr ⟨?_, unitB K, Or.inl rfl, Or.inr (invV K).ge, unitB K⟩, ?_⟩
  · change (1 : K.Carrier)*1 + -(0*K.inv K.varpi) = 1
    simp
  · intro h
    have e : 0 ≤ K.val (K.inv K.varpi) := h.2.2.2.1.resolve_left (invNZ K)
    rw [invV] at e
    omega

lemma exampleK : Nonempty ValuedField := by
  exact ⟨{
    Carrier := ℚ
    zero := 0
    one := 1
    add := (· + ·)
    neg := (-·)
    mul := (· * ·)
    inv := (·⁻¹)
    zero_ne_one := zero_ne_one
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_neg := add_neg_cancel
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    one_mul := one_mul
    left_distrib := mul_add
    mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
    val := padicValRat 2
    val_one := by simp
    val_neg := fun a _ => padicValRat.neg a
    val_mul := fun _ _ h k => padicValRat.mul h k
    val_add_ge := fun _ _ _ _ h => padicValRat.min_le_padicValRat_add h
    varpi := ↑(2 : ℕ)
    varpi_ne_zero := by norm_num
    val_varpi := padicValRat.self (by decide : 1 < 2) }⟩

end OMA.Aux_mo_282620
open OMA.Aux_mo_282620

theorem OMA.solution : type_of% @OMA.S_mo_282620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, exampleK⟩
  · intro E Y
    refine ⟨projectV, ?_, kerV, ontoV⟩
    rintro ⟨x,h⟩ ⟨y,k⟩ e
    cases e
    rfl
  · intro E Y
    constructor
    · intro h c
      obtain ⟨x,rfl⟩ := ontoV (E := E) c
      exact (kerV x).mpr (h x)
    · exact fun h x => (kerV x).mp (h _)
  · refine ⟨⟨fun _ => 1, fun _ => rfl⟩, fun h => ?_⟩
    exact (by decide : (1 : ℤ) ≠ 0) (congrFun h ⟨0, by decide⟩)
  · intro c
    funext i
    have h : -c.vec i = c.vec i := congrFun (c.galois_inv true) i
    omega
  · refine ⟨datumA, rfl, (![0,1] : Fin 2 → ℤ), fun h => ?_⟩
    exact (by decide : (1 : ℤ) ≠ 0) (congrFun h (0 : Fin 2))
  · intro K
    refine ⟨goodId K 0, goodMul 0, (twist _).mpr (goodId K 1), ?_,
      distinctM K, diagConj K, fun P hp => obstruction P hp⟩
    exact fun M N h k => (twist _).mpr (goodMul 1 M N ((twist _).mp h) ((twist _).mp k))
