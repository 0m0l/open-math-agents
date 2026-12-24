import OMAStatements.S_mo_277157
import Mathlib

-- Problem: mo-277157
-- Upstream: https://mathoverflow.net/questions/277157
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_277157
open OMA.S_mo_277157 Module LinearMap

local instance : Module (ZMod 2) Bool :=
  AddCommGroup.zmodModule (by intro x; rw [two_smul]; cases x <;> rfl)

theorem ve {d} (u v : Vec d) : vecEq u v = true ↔ u = v := by
  induction d with
  | zero => simp [vecEq, Subsingleton.elim u v]
  | succ d ih =>
    rw [vecEq, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨a,b⟩
      funext i
      exact Fin.cases a (congrFun b) i
    · rintro rfl
      exact ⟨rfl,rfl⟩

theorem consE {d} (b : Bool) (x : Vec d) :
    Fin.consEquiv (fun _ : Fin (d+1) => Bool) (b,x) = vecCons b x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem ex (d) (P : Vec d → Bool) : existsVec d P = true ↔ ∃ x, P x = true := by
  induction d with
  | zero =>
    rw [existsVec]
    exact ⟨fun h => ⟨_,h⟩, fun ⟨x,h⟩ => Subsingleton.elim x (fun i => Fin.elim0 i) ▸ h⟩
  | succ d ih =>
    rw [existsVec, Bool.or_eq_true, ih, ih]
    constructor
    · rintro (⟨x,h⟩|⟨x,h⟩) <;> exact ⟨_,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective x
      rw [consE] at h
      cases b
      · exact Or.inl ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩

theorem cnt (d) (P : Vec d → Bool) :
    countVec d P = ∑ x, if P x then 1 else 0 := by
  induction d with
  | zero => rw [countVec, Fintype.sum_unique]; congr 2
  | succ d ih =>
    rw [countVec, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [consE]

theorem lg (n : ℕ) : log2Nat (2^n) = n := by
  induction n with
  | zero => simp [log2Nat]
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < 2^n := by positivity
    generalize 2^n = m at *
    cases m with
    | zero => omega
    | succ m =>
      rw [show (m+1)*2 = m*2+2 by omega, log2Nat, show (m*2+2)/2 = m+1 by omega, ih]
      omega

noncomputable section
abbrev D {d} (S : Submodule (ZMod 2) (Vec d)) := finrank (ZMod 2) S

theorem dim {d} (P : Vec d → Bool) (S : Submodule (ZMod 2) (Vec d))
    (h : ∀ x, P x = true ↔ x ∈ S) : log2Nat (countVec d P) = D S := by
  classical
  have e : countVec d P = Nat.card S := by
    rw [cnt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [h]
  rw [e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card, lg]

theorem rank {d e} (a : Vec d →ₗ[ZMod 2] Vec e) (S : Submodule (ZMod 2) (Vec d)) :
    D (S.map a) + D (S ⊓ ker a) = D S := by
  have h := finrank_range_add_finrank_ker (a.domRestrict S)
  rw [range_domRestrict] at h
  have eq : (ker (a.domRestrict S)).map S.subtype = S ⊓ ker a := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  unfold D
  rw [← eq, ← (Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq]
  exact h

def lin {d e} (a : Vec d → Vec e) (h : IsF2Linear a) : Vec d →ₗ[ZMod 2] Vec e :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := a
      map_add' := h
      map_zero' := by
        have hh : a 0 = a 0 + a 0 := by simpa only [zero_add] using
          (show a (0 + 0) = a 0 + a 0 from h 0 0)
        exact (add_left_cancel (show a 0 + a 0 = a 0 + 0 by rw [← hh, add_zero])) }

def F (f p : ℕ) : Submodule (ZMod 2) (Vec (f+p+p)) where
  carrier := {x | ∀ i, f ≤ i.val → x i = false}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, hx i hi, hy i hi]
    rfl
  smul_mem' := by
    intro a x hx i hi
    rw [Pi.smul_apply, hx i hi]
    exact smul_zero a

theorem fixed (f p) (x : Vec (f+p+p)) : isFixedVec f p x = true ↔ x ∈ F f p := by
  have aux (k) (hk : k ≤ f+p+p) : isFixedVec.go f p x k hk = true ↔
      ∀ i, i.val < k → f ≤ i.val → x i = false := by
    induction k with
    | zero => simp [isFixedVec.go]
    | succ k ih =>
      rw [isFixedVec.go, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨a,b⟩ i hi fi
        by_cases e : i.val = k
        · subst k
          simpa [Nat.not_lt.mpr fi] using a
        exact b i (by omega) fi
      · intro h
        refine ⟨?_,fun i hi => h i (by omega)⟩
        split
        · rfl
        · simp [h ⟨k,by omega⟩ (by simp) (by simp; omega)]
  unfold isFixedVec
  rw [aux]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

def sw (f p) (i : Fin (f+p+p)) : Fin (f+p+p) :=
  if _h : i.val < f then i else if _h : i.val < f+p then ⟨i.val+p,by omega⟩ else ⟨i.val-p,by omega⟩

theorem twice (f p) (i : Fin (f+p+p)) : sw f p (sw f p i) = i := by
  unfold sw
  by_cases a : i.val < f
  · simp [a]
  by_cases b : i.val < f+p
  · have c : ¬ i.val+p < f := by omega
    have e : ¬ i.val+p < f+p := by omega
    simp [a,b,c,e]
  · have c : ¬ i.val-p < f := by omega
    have e : i.val-p < f+p := by omega
    simp [a,b,c,e,Nat.sub_add_cancel (show p ≤ i.val by omega)]

def T (f p) : Vec (f+p+p) →ₗ[ZMod 2] Vec (f+p+p) :=
  lin (fun x i => x i + x (sw f p i)) (by
    intro x y
    funext i
    exact add_add_add_comm (x i) (y i) (x (sw f p i)) (y (sw f p i)))

theorem bb (x : Bool) : x + x = 0 := by cases x <;> rfl

theorem splitT (f p) : ker (T f p) = F f p ⊔ range (T f p) := by
  apply le_antisymm
  · intro x hx
    let y : Vec (f+p+p) := fun i => if i.val < f+p then x i else 0
    refine Submodule.mem_sup.mpr ⟨x + T f p y, ?_, T f p y, ⟨y,rfl⟩, ?_⟩
    · intro i hi
      have h := congrFun (mem_ker.mp hx) i
      change x i + x (sw f p i) = 0 at h
      change x i + (y i + y (sw f p i)) = 0
      by_cases a : i.val < f+p
      · have b : ¬ (sw f p i).val < f+p := by
          simp [sw, Nat.not_lt.mpr hi,a]
        simp [y,a,b,bb]
      · have b : (sw f p i).val < f+p := by
          simp [sw, Nat.not_lt.mpr hi,a]; omega
        simpa [y,a,b] using h
    · funext i
      simp only [Pi.add_apply, add_assoc, bb, add_zero]
  · apply sup_le
    · intro x hx
      apply mem_ker.mpr
      funext i
      change x i + x (sw f p i) = 0
      by_cases hi : i.val < f
      · simp [sw,hi,bb]
      have a : f ≤ (sw f p i).val := by unfold sw; split_ifs <;> simp <;> omega
      rw [hx i (by omega), hx _ a]
      rfl
    · rintro _ ⟨x,rfl⟩
      apply mem_ker.mpr
      funext i
      change (x i + x (sw f p i)) + (x (sw f p i) + x (sw f p (sw f p i))) = 0
      rw [twice, add_comm (x (sw f p i)), bb]

theorem dims (f p) : D (F f p) + 2 * D (range (T f p)) =
    finrank (ZMod 2) (Vec (f+p+p)) := by
  have eq : F f p ⊓ range (T f p) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,y,rfl⟩
    change T f p y = 0
    funext i
    by_cases h : i.val < f
    · change y i + y (sw f p i) = 0
      simp [sw,h,bb]
    exact hx i (by omega)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (F f p) (range (T f p))
  rw [eq, finrank_bot] at a
  have b := finrank_range_add_finrank_ker (T f p)
  rw [splitT] at b
  unfold D
  omega

variable {N : ℕ} (C : Z2ChainComplex N)
abbrev A (k) := F (C.fDim k) (C.pDim k)
abbrev t (k) := T (C.fDim k) (C.pDim k)
abbrev d (k) := lin (C.bdry k) (C.bdry_lin k)
abbrev B (k) := range (d C k)
abbrev G (k) := (A C (k+1)).map (d C k)
abbrev R (k) := range (t C k)
abbrev Q (k) := (B C k).map (t C k)

theorem commute (k) (x) : d C k (t C (k+1) x) = t C k (d C k x) := by
  have inv (f p) (v : Vec (f+p+p)) : T f p v = v + invMap f p v := by
    funext i
    change v i + v (sw f p i) = v i + invMap f p v i
    unfold sw invMap
    split_ifs <;> rfl
  unfold t
  rw [inv, inv, map_add]
  exact congrArg (fun z => d C k x + z) (C.bdry_equiv k x)

theorem bound (k) : D (B C k) + D (Q C (k+1)) ≤
    D (G C k) + D (Q C k) + D (R C (k+1)) := by
  have e : (R C (k+1)).map (d C k) = Q C k := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨_,⟨y,rfl⟩,(commute C k y).symm⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨_,⟨y,rfl⟩,commute C k y⟩
  have l : Q C (k+1) ≤ (ker (d C k)).map (t C (k+1)) := by
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,mem_ker.mpr (C.bdry_sq k y),rfl⟩
  have h := rank (d C k) (ker (t C (k+1)))
  rw [inf_comm, show (ker (t C (k+1))).map (d C k) = G C k ⊔ Q C k by
    unfold t
    rw [splitT, Submodule.map_sup, ← e]
    ] at h
  have i := rank (t C (k+1)) (ker (d C k))
  have j := Submodule.finrank_sup_add_finrank_inf_eq (G C k) (Q C k)
  have m := Submodule.finrank_mono l
  have n := finrank_range_add_finrank_ker (d C k)
  have o := finrank_range_add_finrank_ker (t C (k+1))
  unfold B R D at *
  omega

def Z : ∀ k, Submodule (ZMod 2) (Vec (totalDim C k))
  | 0 => ⊤
  | k+1 => ker (d C k)

theorem cyc (k) (x) : isCycle C k x = true ↔ x ∈ Z C k := by
  cases k with
  | zero => simp [isCycle,Z]
  | succ k => rw [isCycle,ve,Z,mem_ker]; rfl

theorem bt (k) : bettiTotal C k + D (B C k) = D (Z C k) := by
  have l : B C k ≤ Z C k := by
    cases k with
    | zero => exact le_top
    | succ k =>
      rintro _ ⟨x,rfl⟩
      exact mem_ker.mpr (C.bdry_sq k x)
  unfold bettiTotal
  rw [dim _ _ (cyc C k), dim _ (B C k) (by intro x; unfold isBoundary; rw [ex]; simp only [ve]; rfl)]
  exact Nat.sub_add_cancel (Submodule.finrank_mono l)

theorem bf (k) : bettiFixed C k + D (G C k) = D (A C k ⊓ Z C k) := by
  have l : G C k ≤ A C k ⊓ Z C k := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(fixed _ _ _).mp (C.bdry_fixed k x ((fixed _ _ x).mpr hx)),?_⟩
    cases k with
    | zero => trivial
    | succ k => exact mem_ker.mpr (C.bdry_sq k x)
  unfold bettiFixed
  rw [dim _ (A C k ⊓ Z C k) (by intro x; rw [Bool.and_eq_true,fixed,cyc]; rfl),
    dim _ (G C k) (by intro x; unfold isFixedBoundary; rw [ex]; simp only [Bool.and_eq_true,fixed,ve]; rfl)]
  exact Nat.sub_add_cancel (Submodule.finrank_mono l)

theorem accum (n) :
    ∃ r : ℕ, D (Q C n) ≤ r ∧ sumNat n (bettiTotal C) + D (B C n) =
      sumNat n (bettiFixed C) + D (G C n) + 2*r := by
  induction n with
  | zero =>
    refine ⟨D (R C 0), Submodule.finrank_mono ?_, ?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    rw [sumNat,sumNat,bt,bf,Z,inf_top_eq]
    unfold D
    rw [finrank_top]
    exact (dims _ _).symm
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih
    have h := bound C n
    have a := bt C (n+1)
    have b := bf C (n+1)
    rw [Z] at a b
    have c := rank (d C n) (A C (n+1))
    have e : D (B C n) + D (ker (d C n)) = D (A C (n+1)) + 2 * D (R C (n+1)) :=
      (finrank_range_add_finrank_ker (d C n)).trans (dims _ _).symm
    change D (G C n) + _ = _ at c
    rw [sumNat,sumNat]
    exact ⟨r + D (G C n) + D (R C (n+1)) - D (B C n), by omega, by omega⟩

theorem parity (n : ℕ) (u : ℕ → ℕ) :
    (2 : ℤ) ∣ altSumInt n (fun k => u k) - (sumNat n u : ℤ) := by
  induction n with
  | zero => simp [altSumInt,sumNat]
  | succ n ih =>
    rw [altSumInt,sumNat]
    split <;> omega

theorem smith :
    sumNat N (bettiFixed C) ≤ sumNat N (bettiTotal C) ∧
    2 ∣ (sumNat N (bettiTotal C) - sumNat N (bettiFixed C)) ∧
    (2 : Int) ∣ (altSumInt N (fun k => (bettiTotal C k : Int)) -
      altSumInt N (fun k => (bettiFixed C k : Int))) := by
  have z : totalDim C (N+1) = 0 := by
    obtain ⟨a,b⟩ := C.dim_zero_gt (N+1) (by omega)
    simp [totalDim,a,b]
  have sub : Subsingleton (Vec (totalDim C (N+1))) := by rw [z]; infer_instance
  have h : B C N = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,rfl⟩
    change d C N x = 0
    rw [sub.elim x 0, map_zero]
  have g : G C N = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← h]
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨r,_,e⟩ := accum C N
  rw [h,g] at e
  simp only [D, finrank_bot,add_zero] at e
  have a := parity N (bettiTotal C)
  have b := parity N (bettiFixed C)
  omega

theorem trivialAction (h : ∀ k, C.pDim k = 0) : bettiFixed C = bettiTotal C := by
  have eq (k) : A C k = ⊤ := by
    apply eq_top_iff.mpr
    intro x _ i hi
    have l := i.isLt
    have hp := h k
    omega
  funext k
  have a := bf C k
  unfold G at a
  rw [eq,eq,Submodule.map_top,top_inf_eq] at a
  exact Nat.add_right_cancel (a.trans (bt C k).symm)

end
end OMA.Aux_mo_277157

open OMA.Aux_mo_277157 OMA.S_mo_277157

theorem OMA.solution : type_of% @OMA.S_mo_277157.main := by
  refine ⟨?_,fun _ C => smith C,?_,?_⟩
  · intro n u v
    dsimp only
    induction n with
    | zero => simp only [sumNat,altSumInt]; omega
    | succ n ih =>
      rw [sumNat,altSumInt,altSumInt]
      split <;> omega
  · intro g c C a b
    have h := (smith C).1
    omega
  · intro n C h
    rw [trivialAction C h]
