import OMAStatements.S_mo_219403
import Mathlib

-- Problem: mo-219403
-- Upstream: https://mathoverflow.net/questions/219403
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_219403
open OMA.S_mo_219403

lemma compat (S : DirectedSystem) (i j : S.I) (h : S.le i j) (x : (S.ring i).Carrier) :
    (dirLimIn S j).toFun ((S.trans h).toFun x) = (dirLimIn S i).toFun x :=
  Quot.sound (r := dirLimRel S) ⟨j, S.le_refl j, h, S.trans_refl j _⟩

lemma negmap {A B : CRing} (f : OMA.S_mo_219403.RingHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg, f.map_zero]
  have e := congrArg (B.add (B.neg (f.toFun x))) h
  rw [← B.add_assoc, B.add_comm (B.neg _) (f.toFun x), B.add_neg, B.zero_add,
    B.add_comm _ B.zero, B.zero_add] at e
  exact e

lemma liftPair (S : DirectedSystem) (a b : (dirLimRing S).Carrier) :
    ∃ i x y, (dirLimIn S i).toFun x = a ∧ (dirLimIn S i).toFun y = b := by
  induction a using Quot.inductionOn with
  | _ p =>
    induction b using Quot.inductionOn with
    | _ q =>
      exact ⟨S.ub p.1 q.1, _, _, compat S _ _ (S.le_ub_left _ _) p.2,
        compat S _ _ (S.le_ub_right _ _) q.2⟩

lemma bound (A : Int) (k : Nat) (a : Fin (k+1) → Int) :
    ∃ C : Int, ∀ m : Nat, 1 ≤ m → -(C * (m : Int)^k) ≤ A * evalPolyAux k a m ∧
      A * evalPolyAux k a m ≤ C * (m : Int)^k := by
  induction k with
  | zero =>
    refine ⟨(A * a ⟨0, by omega⟩).natAbs, fun m _ => ?_⟩
    rw [evalPolyAux, Int.pow_zero, Int.mul_one]
    omega
  | succ k ih =>
    obtain ⟨C,h⟩ := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let r := A * a ⟨k+1, by omega⟩
    refine ⟨C + (r.natAbs : Int), fun m hm => ?_⟩
    have e := h m hm
    have u := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega)
      (show 0 ≤ C * (m : Int)^k by omega)
    rw [Int.mul_one, Int.mul_assoc, ← Int.pow_succ] at u
    have v : 0 ≤ (m : Int)^(k+1) := Int.pow_nonneg (by omega)
    have l := Int.mul_le_mul_of_nonneg_right (show -(r.natAbs : Int) ≤ r by omega) v
    rw [Int.neg_mul] at l
    have t := Int.mul_le_mul_of_nonneg_right (show r ≤ (r.natAbs : Int) by omega) v
    rw [evalPolyAux, Int.mul_add, ← Int.mul_assoc, Int.add_mul, Int.ofNat_eq_natCast,
      Int.natCast_pow]
    change C * (m : Int)^k ≤ C * (m : Int)^(k+1) at u
    unfold r at *
    omega

lemma compareAux (A B : Int) (k : Nat) (a b : Fin (k+1) → Int) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m →
      (B * evalPolyAux k a m ≤ A * evalPolyAux k b m ↔ lexLeAux A B k a b) := by
  induction k with
  | zero => exact ⟨0, fun _ _ => by simp [evalPolyAux, lexLeAux]⟩
  | succ k ih =>
    let x := fun i : Fin (k+1) => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let y := fun i : Fin (k+1) => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    obtain ⟨N,h⟩ := ih x y
    obtain ⟨C,hc⟩ := bound B k x
    obtain ⟨D,hd⟩ := bound A k y
    refine ⟨N + (C+D).toNat + 1, fun m hm => ?_⟩
    have e := h m (by omega)
    have u := (hc m (by omega))
    have v := (hd m (by omega))
    have w := Int.mul_lt_mul_of_pos_right (show C+D < (m : Int) by omega)
      (show 0 < (m : Int)^k by
        exact Int.pow_pos (by omega))
    rw [Int.add_mul, Int.mul_comm (m : Int) ((m : Int)^k), ← Int.pow_succ] at w
    change C * (m : Int)^k + D * (m : Int)^k < (m : Int)^(k+1) at w
    rw [evalPolyAux, evalPolyAux, lexLeAux, Int.mul_add, Int.mul_add A, ← Int.mul_assoc, ← Int.mul_assoc A]
    simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
    let r := B * a (⟨_, Nat.lt_succ_self _⟩)
    let s := A * b (⟨_, Nat.lt_succ_self _⟩)
    change B * evalPolyAux k x m + r * (m : Int)^(k+1) ≤
      A * evalPolyAux k y m + s * (m : Int)^(k+1) ↔ r < s ∨ r = s ∧ lexLeAux A B k x y
    have pos : 0 ≤ (m : Int)^(k+1) := by exact Int.pow_nonneg (by omega)
    rcases Int.lt_trichotomy r s with l|l|l
    · have t := Int.mul_le_mul_of_nonneg_right (show r+1 ≤ s by omega) pos
      rw [Int.add_mul, Int.one_mul] at t
      unfold r s at *
      omega
    · rw [l, Int.add_le_add_iff_right]
      simp [e]
    · have t := Int.mul_le_mul_of_nonneg_right (show s+1 ≤ r by omega) pos
      rw [Int.add_mul, Int.one_mul] at t
      unfold r s at *
      omega

lemma equivG (d : Nat) (P Q : HilbPoly d) : giesekerLe P Q ↔ lexLe P Q := by
  obtain ⟨N,h⟩ := compareAux (P.coeffs (⟨_, Nat.lt_succ_self _⟩)) (Q.coeffs (⟨_, Nat.lt_succ_self _⟩)) d P.coeffs Q.coeffs
  constructor
  · rintro ⟨M,g⟩
    exact (h (max N M) (Nat.le_max_left ..)).mp (g _ (Nat.le_max_right ..))
  · exact fun g => ⟨N, fun m hm => (h m hm).mpr g⟩

lemma slopeG (d : Nat) (P Q : HilbPoly (d+1)) (h : giesekerLe P Q) : slopeLe P Q := by
  have e := (equivG _ _ _).mp h
  unfold lexLe at e
  rw [lexLeAux, Int.mul_comm (Q.coeffs _) (P.coeffs _)] at e
  have u := e.resolve_left (Int.lt_irrefl _)
  cases d with
  | zero => exact u.2
  | succ d =>
    have t := u.2
    rw [lexLeAux] at t
    exact t.elim Int.le_of_lt (fun z => Int.le_of_eq z.1)

lemma isoG (d : Nat) (C : FiberCategory d) (E F : C.Obj)
    (h : C.IsIso E F) (s : IsGiesekerSemistable C E) : IsGiesekerSemistable C F := by
  refine ⟨C.pure_of_iso h s.1, ?_⟩
  intro X hx nx nf
  obtain ⟨Y,hy,i⟩ := C.sub_transport (C.iso_symm h) X hx
  rw [C.hilb_of_iso i nx (C.nonzero_of_iso i nx),
    C.hilb_of_iso (C.iso_symm h) nf (C.nonzero_of_iso (C.iso_symm h) nf)]
  exact s.2 Y hy _ _

lemma isoS (d : Nat) (C : FiberCategory (d+1)) (E F : C.Obj)
    (h : C.IsIso E F) (s : IsSlopeSemistable C E) : IsSlopeSemistable C F := by
  refine ⟨C.pure_of_iso h s.1, ?_⟩
  intro X hx nx nf
  obtain ⟨Y,hy,i⟩ := C.sub_transport (C.iso_symm h) X hx
  rw [C.hilb_of_iso i nx (C.nonzero_of_iso i nx),
    C.hilb_of_iso (C.iso_symm h) nf (C.nonzero_of_iso (C.iso_symm h) nf)]
  exact s.2 Y hy _ _

lemma reflectEq (S : DirectedSystem) (i : S.I) (x y : (S.ring i).Carrier)
    (h : (dirLimIn S i).toFun x = (dirLimIn S i).toFun y) :
    ∃ (k : S.I) (e : S.le i k), (S.trans e).toFun x = (S.trans e).toFun y := by
  let r : Setoid (Sigma fun j => (S.ring j).Carrier) :=
    { r := dirLimRel S
      iseqv := by
        constructor
        · exact fun p => ⟨_, S.le_refl p.1, S.le_refl p.1, rfl⟩
        · rintro p q ⟨k,a,b,e⟩
          exact ⟨k,b,a,e.symm⟩
        · rintro p q t ⟨k,a,b,e⟩ ⟨l,c,d,f⟩
          have u := S.le_ub_left k l
          have v := S.le_ub_right k l
          refine ⟨_, S.le_trans a u, S.le_trans d v, ?_⟩
          rw [← S.trans_comp a u p.2, ← S.trans_comp d v t.2, e, ← f, S.trans_comp, S.trans_comp] }
  have eq : Quotient.mk r ⟨i,x⟩ = Quotient.mk r ⟨i,y⟩ := h
  obtain ⟨k,a,b,e⟩ := Quotient.exact eq
  exact ⟨k,a,e⟩

abbrev D := dyadicPolySystem

lemma coeff (i k : Nat) (e : D.le i k) (t : Nat) :
    ((D.trans e).toFun zpolyVar).1 t = if t = 2^(k-i) then 1 else 0 := by
  let s := 2^(k-i)
  have hs : 0 < s := Nat.pow_pos (by decide)
  change (if t % s == 0 then (if t / s == 1 then (1 : Int) else 0) else 0) =
    if t = s then 1 else 0
  by_cases h : t = s
  · subst t
    simp [Nat.div_self hs]
  · have u := Nat.div_add_mod t s
    by_cases v : t % s = 0
    · have w : t / s ≠ 1 := by
        intro w
        rw [w, Nat.mul_one, v, Nat.add_zero] at u
        exact h u.symm
      simp [v,w,h]
    · simp [v,h]

lemma zeroSum (f : Nat → Int) (n : Nat) (h : ∀ i, i ≤ n → f i = 0) : sumNatInt f n = 0 := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih => rw [sumNatInt, ih (fun i hi => h i (by omega)), h _ (by omega), Int.add_zero]

lemma strictD (n : Nat) : ¬ ∃ b : (dirLimRing D).Carrier,
    (dirLimIn D (n+1)).toFun zpolyVar =
    (dirLimRing D).mul b ((dirLimIn D n).toFun zpolyVar) := by
  rintro ⟨b,h⟩
  induction b using Quot.inductionOn with
  | _ p =>
    let j : Nat := p.1
    let l := max j (n+1)
    have a : D.le j l := Nat.le_max_left _ _
    have c : D.le (n+1) l := Nat.le_max_right _ _
    have d : D.le n l := Nat.le_trans (Nat.le_succ n) c
    change _ = (dirLimRing D).mul ((dirLimIn D j).toFun p.2) _ at h
    erw [← compat D _ _ c, ← compat D _ _ a, ← compat D _ _ d, ← (dirLimIn D l).map_mul] at h
    obtain ⟨k,e,g⟩ := reflectEq D l _ _ h
    change Nat at k
    erw [(D.trans e).map_mul, D.trans_comp, D.trans_comp, D.trans_comp] at g
    let t := 2^(k-(n+1))
    have hk : n+1 ≤ k := D.le_trans c e
    have lt : t < 2^(k-n) := by
      rw [show k-n = k-(n+1)+1 by omega, Nat.pow_succ]
      have ht : 0 < t := Nat.pow_pos (by decide)
      change t < t * 2
      omega
    let b' : ZPoly := (D.trans (D.le_trans a e)).toFun p.2
    have z := congrArg (fun q : ZPoly => q.1 t) g
    change ((D.trans (D.le_trans c e)).toFun zpolyVar).1 t =
      sumNatInt (fun i => b'.1 i * ((D.trans (D.le_trans d e)).toFun zpolyVar).1 (t-i)) t at z
    erw [coeff, if_pos rfl, zeroSum] at z
    · omega
    · intro i _
      erw [coeff, if_neg (show t-i ≠ 2^(k-n) by omega), Int.mul_zero]

lemma squareD (n : Nat) :
    (dirLimIn D n).toFun zpolyVar = (dirLimRing D).mul
      ((dirLimIn D (n+1)).toFun zpolyVar) ((dirLimIn D (n+1)).toFun zpolyVar) := by
  have h : D.le n (n+1) := Nat.le_succ n
  erw [← compat D n _ h, ← (dirLimIn D (n+1)).map_mul]
  apply congrArg (dirLimIn D (n+1)).toFun
  apply Subtype.ext
  funext k
  change ((D.trans h).toFun zpolyVar).1 k = zpolyMulFn zpolyVar.1 zpolyVar.1 k
  erw [coeff, show n+1-n = 1 by omega]
  change (if k = 2 then (1 : Int) else 0) =
    sumNatInt (fun i => (if i == 1 then 1 else 0) * (if k-i == 1 then 1 else 0)) k
  by_cases e : k = 2
  · subst k
    decide
  · rw [if_neg e, eq_comm]
    apply zeroSum
    intro i hi
    by_cases u : i = 1
    · simp [u, show k-1 ≠ 1 by omega]
    · simp [u]

lemma bundleS (a b : Int) : IsSlopeSemistable p1FiberCat (.rank2 a b : P1Bundle) ↔ a = b := by
  constructor
  · intro h
    have l := h.2 (P1Bundle.line a) (Or.inl (Int.le_refl _)) trivial trivial
    have r := h.2 (P1Bundle.line b) (Or.inr (Int.le_refl _)) trivial trivial
    change 2 * (a+1) ≤ 1 * (a+b+2) at l
    change 2 * (b+1) ≤ 1 * (a+b+2) at r
    omega
  · rintro rfl
    refine ⟨trivial, ?_⟩
    intro X hx _ _
    change P1Bundle at X
    cases X with
    | line c =>
      change c ≤ a ∨ c ≤ a at hx
      change 2 * (c+1) ≤ 1 * (a+a+2)
      omega
    | rank2 c d =>
      have u : c+d ≤ a+a := hx.1
      change 2 * (c+d+2) ≤ 2 * (a+a+2)
      omega

lemma bundleG (a b : Int) : IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a b) ↔ a = b := by
  rw [← bundleS]
  constructor
  · exact fun h => ⟨h.1, fun X hx nx ne => slopeG 0 _ _ (h.2 X hx nx ne)⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro X hx nx ne
    apply (equivG _ _ _).mpr
    unfold lexLe
    rw [lexLeAux]
    exact Or.inr ⟨Int.mul_comm _ _, h.2 X hx nx ne⟩

lemma liftList (S : DirectedSystem)
    (L : List ((dirLimRing S).Carrier × (dirLimRing S).Carrier)) :
    ∃ (i : S.I) (T : List ((S.ring i).Carrier × (S.ring i).Carrier)),
      T.map (fun q => ((dirLimIn S i).toFun q.1, (dirLimIn S i).toFun q.2)) = L := by
  induction L with
  | nil => exact ⟨S.i0, [], rfl⟩
  | cons p L ih =>
    obtain ⟨i,x,y,hx,hy⟩ := liftPair S p.1 p.2
    obtain ⟨j,T,h⟩ := ih
    let a := S.trans (S.le_ub_left i j)
    let b := S.trans (S.le_ub_right i j)
    refine ⟨S.ub i j, (a.toFun x,a.toFun y) :: T.map (fun q => (b.toFun q.1,b.toFun q.2)), ?_⟩
    simp only [List.map_cons, List.map_map, Function.comp_def, a, b, compat, hx, hy, h]

end OMA.Aux_mo_219403

open OMA.S_mo_219403 OMA.Aux_mo_219403 in
theorem OMA.solution : type_of% @OMA.S_mo_219403.main := by
  refine ⟨?_, ⟨equivG, ?_, slopeG, isoG, isoS⟩, ⟨?_, ?_, ?_⟩,
    ⟨squareD, strictD, fun a b => ⟨bundleG a b, bundleS a b⟩, ?_,
      fun a b h g => h ((bundleG a b).mp g)⟩⟩
  · intro S
    refine ⟨compat S, ?_, ?_⟩
    · intro C f h
      let g : (dirLimRing S).Carrier → C.Carrier := Quot.lift
        (r := dirLimRel S) (fun p => (f p.1).toFun p.2) (by
          rintro p q ⟨k,a,b,e⟩
          rw [← h _ _ a p.2, ← h _ _ b q.2, e])
      let u : OMA.S_mo_219403.RingHom (dirLimRing S) C :=
        { toFun := g
          map_zero := (f S.i0).map_zero
          map_one := (f S.i0).map_one
          map_add := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
            change (f (S.ub p.1 q.1)).toFun ((S.ring _).add
              ((S.trans (S.le_ub_left p.1 q.1)).toFun p.2)
              ((S.trans (S.le_ub_right p.1 q.1)).toFun q.2)) = _
            rw [(f _).map_add, h, h]
          map_mul := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
            change (f (S.ub p.1 q.1)).toFun ((S.ring _).mul
              ((S.trans (S.le_ub_left p.1 q.1)).toFun p.2)
              ((S.trans (S.le_ub_right p.1 q.1)).toFun q.2)) = _
            rw [(f _).map_mul, h, h]
            }
      exact ⟨u, fun _ _ => rfl, fun _ e z => Quot.inductionOn z fun p => e p.1 p.2⟩
    · rintro Q ⟨z,o,a,n,m,p⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        unfold IsPrimeIdeal pullbackIdeal
        let f := dirLimIn S i
        refine ⟨by rw [f.map_zero]; exact z, by rw [f.map_one]; exact o, ?_, ?_, ?_, ?_⟩
        · intro x y
          rw [f.map_add]
          exact a _ _
        · intro x
          rw [negmap]
          exact n _
        · intro r x
          rw [f.map_mul]
          exact m _ _
        · intro x y
          rw [f.map_mul]
          exact p _ _
      · intro x y hy
        obtain ⟨i,u,v,rfl,rfl⟩ := liftPair S x y
        exact ⟨i,u,v,rfl,rfl,hy⟩
      · intro i x s y t
        unfold pullbackIdeal
        constructor
        · intro e
          refine ⟨i,S.le_refl i,?_⟩
          rw [(dirLimIn S i).map_add, negmap, (dirLimIn S i).map_mul,
            (dirLimIn S i).map_mul, compat, compat, compat, compat]
          exact e
        · rintro ⟨k,h,e⟩
          rw [(dirLimIn S k).map_add, negmap, (dirLimIn S k).map_mul,
            (dirLimIn S k).map_mul, compat, compat, compat, compat] at e
          exact e
  · intro d P Q R
    refine ⟨⟨0,fun _ _ => Int.le_refl _⟩, ?_, ?_⟩
    · rintro ⟨N,h⟩ ⟨M,g⟩
      refine ⟨N+M, fun m hm => ?_⟩
      have u := Int.mul_le_mul_of_nonneg_left (h m (by omega)) (Int.le_of_lt R.lead_pos)
      have v := Int.mul_le_mul_of_nonneg_left (g m (by omega)) (Int.le_of_lt P.lead_pos)
      apply Int.le_of_mul_le_mul_left _ Q.lead_pos
      rw [Int.mul_left_comm (R.coeffs _) (Q.coeffs _),
        Int.mul_left_comm (R.coeffs _) (P.coeffs _)] at u
      rw [Int.mul_left_comm (P.coeffs _) (Q.coeffs _)] at v
      exact Int.le_trans u v
    · obtain ⟨N,h⟩ := compareAux (P.coeffs ⟨d,by omega⟩) (Q.coeffs ⟨d,by omega⟩) d P.coeffs Q.coeffs
      by_cases e : lexLe P Q
      · exact Or.inl ((equivG _ _ _).mpr e)
      · exact Or.inr ⟨N, fun m hm => (Int.le_total _ _).resolve_left (fun u => e ((h m hm).mp u))⟩
  · intro d M S F Fi h e
    let i := S.i0
    let f := dirLimIn S i
    refine ⟨M.flat_of_iso (e i) (M.flat_pullback f _ (h i).1), ?_⟩
    intro K hk t
    exact isoG d (M.geomFiber K) _ _
      ((M.geomFiber K).iso_trans ((M.geomFiber K).iso_symm (M.fiber_pullback f t (Fi i)))
        (M.fiber_iso t (e i))) ((h i).2 K hk (ringHomComp t f))
  · intro d M S F Fi h e
    let i := S.i0
    let f := dirLimIn S i
    refine ⟨M.flat_of_iso (e i) (M.flat_pullback f _ (h i).1), ?_⟩
    intro K hk t
    exact isoS d (M.geomFiber K) _ _
      ((M.geomFiber K).iso_trans ((M.geomFiber K).iso_symm (M.fiber_pullback f t (Fi i)))
        (M.fiber_iso t (e i))) ((h i).2 K hk (ringHomComp t f))
  · intro S Q _ L h
    obtain ⟨i,T,rfl⟩ := liftList S L
    refine ⟨i,T,(List.length_map _).symm,?_,rfl⟩
    intro q hq
    exact h _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  · intro a
    exact ⟨⟨trivial, fun _ _ _ => (bundleG a a).mpr rfl⟩,
      ⟨trivial, fun _ _ _ => (bundleS a a).mpr rfl⟩⟩
