import OMAStatements.S_mo_395301
import Mathlib

open OMA.S_mo_395301 LieAlgebra.SpecialLinear Finset
namespace Lef
noncomputable section
universe u
variable {K M : Type u} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

abbrev EndK (K M : Type u) [Field K] [AddCommGroup M] [Module K M] := Module.End K M
variable {H E F : EndK K M}
def Sh (H T : EndK K M) (n : ℤ) := H*T - T*H = (n:K) • T

lemma diag (x : sl (Fin 2) K) : x.val 1 1 = - x.val 0 0 := by
  have h : Matrix.trace x.val = 0 := x.property
  simp [Matrix.trace, Fin.sum_univ_two] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

lemma expand (x : sl (Fin 2) K) :
    x = x.val 0 0 • sl2H K + x.val 0 1 • sl2E K + x.val 1 0 • sl2F K := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, diag]

local instance (priority := low) endLie : LieRing (Module.End K M) := LieRing.ofAssociativeRing
local instance (priority := low) endAlg : LieAlgebra K (Module.End K M) := LieAlgebra.ofAssociativeAlgebra

lemma rep (he : Sh H E 2) (hf : Sh H F (-2)) (ef : E*F-F*E = H) :
    ∃ r : Sl2Rep K M, r (sl2E K) = E ∧ r (sl2H K) = H ∧ r (sl2F K) = F := by
  let f : sl (Fin 2) K →ₗ[K] EndK K M :=
    { toFun := fun x => x.val 0 0 • H + x.val 0 1 • E + x.val 1 0 • F
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add, smul_smul] }
  have b : ∀ x y, f ⁅x,y⁆ = ⁅f x,f y⁆ := by
    intro x y
    have a : ⁅H,E⁆ = (2:K) • E := by simpa [Sh, LieRing.of_associative_ring_bracket] using he
    have c : ⁅H,F⁆ = (-2:K) • F := by simpa [Sh, LieRing.of_associative_ring_bracket] using hf
    have e : ⁅E,F⁆ = H := ef
    have r := lie_skew E H
    have s := lie_skew F H
    have t := lie_skew F E
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LieSubalgebra.coe_bracket,
      add_lie, lie_add, smul_lie, lie_smul, lie_self, ← r,← s,← t,a,c,e]
    simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, diag]
    module
  refine ⟨{ toLinearMap := f, map_lie' := fun {x y} => b x y }, ?_, ?_, ?_⟩ <;>
    change f _ = _ <;> simp [f, sl2E, sl2H, sl2F]


def W (H : EndK K M) (n : ℤ) (x : M) := H x = (n:K) • x

lemma Sh.act {n i : ℤ} {x : M} (h : Sh H E n) (hx : W H i x) :
    W H (i+n) (E x) := by
  have a := DFunLike.congr_fun h x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, show H x = _ from hx,
    map_smul] at a
  unfold W
  rw [Int.cast_add, add_smul, add_comm]
  exact sub_eq_iff_eq_add.mp a

lemma Sh.power {n : ℤ} (h : Sh H E n) (t : ℕ) : Sh H (E^t) (t*n) := by
  unfold Sh at *
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, show H*(E^t*E) - E^t*E*H =
        (H*E^t - E^t*H)*E + E^t*(H*E-E*H) by noncomm_ring,
        ih,h,smul_mul_assoc,mul_smul_comm,← add_smul]
    push_cast
    ring_nf

lemma Sh.prod {i j : ℤ} (h : Sh H E i) (g : Sh H F j) : Sh H (E*F) (i+j) := by
  unfold Sh at *
  rw [show H*(E*F)-E*F*H = (H*E-E*H)*F + E*(H*F-F*H) by noncomm_ring,
    h,g,smul_mul_assoc,mul_smul_comm,← add_smul,Int.cast_add]

lemma Sh.sum {ι : Type} {s : Finset ι} {f : ι → EndK K M} {n : ℤ}
    (h : ∀ i ∈ s, Sh H (f i) n) : Sh H (∑ i ∈ s, f i) n := by
  unfold Sh
  rw [Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, Finset.smul_sum]
  exact sum_congr rfl h

variable {d : ℕ} {V : Fin (2*d+1) → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
abbrev G (K : Type u) [Field K] (d : ℕ) (V : Fin (2*d+1) → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] := gradingOp K d V
variable {L D : Module.End K (∀ i, V i)}
lemma wt {n : ℤ} {x : ∀ i, V i} :
    W (G K d V) n x ↔ ∀ i, (i.val:ℤ)-d ≠ n → x i = 0 := by
  unfold W
  constructor
  · intro h i hi
    have e : (((i.val:ℤ)-d:ℤ):K) • x i = (n:K) • x i := congrFun h i
    exact (smul_eq_zero.mp (show ((((i.val:ℤ)-d:ℤ):K)-(n:K)) • x i = 0 by
      rw [sub_smul,e,sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi))
  · intro h
    funext i
    change (((i.val:ℤ)-d:ℤ):K) • x i = (n:K) • x i
    by_cases e : (i.val:ℤ)-d = n
    · rw [e]
    simp [h i e]

lemma ws (K : Type u) [Field K] [CharZero K] [∀ i, Module K (V i)]
    (i : Fin (2*d+1)) (v : V i) : W (G K d V) ((i.val:ℤ)-d) (Pi.single i v) :=
  wt.mpr fun j h => Pi.single_eq_of_ne (by rintro rfl; contradiction) _

lemma onlyW {i : Fin (2*d+1)} {n : ℤ} {x : ∀ i, V i}
    (h : W (G K d V) n x) (hi : (i.val:ℤ)-d = n) : Pi.single i (x i) = x := by
  funext j
  by_cases a : j = i
  · subst j; simp
  rw [Pi.single_eq_of_ne a, wt.mp h j (by omega)]

lemma outside {n : ℤ} {x : ∀ i, V i} (h : W (G K d V) n x)
    (hn : n < -(d:ℤ) ∨ d < n) : x = 0 := by
  funext i
  exact wt.mp h i (by omega)

lemma pos : HasDegreePosTwo L ↔ Sh (G K d V) L 2 := by
  constructor
  · intro h
    apply LinearMap.pi_ext
    intro i v
    have a : W (G K d V) ((i.val:ℤ)-d+2) (L (Pi.single i v)) :=
      wt.mpr fun j e => h i v j (by omega)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      show G K d V _ = _ from a, show G K d V _ = _ from ws K i v,
      map_smul, Int.cast_add, add_smul, add_sub_cancel_left]
  · intro h i v j e
    exact wt.mp (h.act (ws K i v)) j (by omega)

lemma neg (h : Sh (G K d V) L (-2)) : HasDegreeNegTwo L :=
  fun i v j e => wt.mp (h.act (ws K i v)) j (by omega)

structure Inv (L B : Module.End K (∀ i, V i)) (t : ℕ) : Prop where
  out : ∀ x, W (G K d V) (-(t:ℤ)) (B x)
  off : ∀ {i : ℤ} {x}, W (G K d V) i x → i ≠ t → B x = 0
  left : ∀ {x}, W (G K d V) (-(t:ℤ)) x → B ((L^t) x) = x
  right : ∀ {x}, W (G K d V) (t:ℤ) x → (L^t) (B x) = x

lemma inverse (h : Sh (G K d V) L 2) (hl : IsHardLefschetz L) (t : ℕ) :
    ∃ B, Inv L B t := by
  by_cases a : t ≤ d
  · let i : Fin (2*d+1) := ⟨d-t,by omega⟩
    let j : Fin (2*d+1) := ⟨2*d-(d-t),by omega⟩
    have hi : (i.val:ℤ)-d = -(t:ℤ) := by dsimp [i]; omega
    have hj : (j.val:ℤ)-d = t := by dsimp [j]; omega
    let f : V i →ₗ[K] V j := (LinearMap.proj j).comp ((L^t).comp (LinearMap.single K V i))
    have bij : Function.Bijective f := by
      have q := hl (d-t) (by omega)
      rw [show d-(d-t)=t by omega] at q
      exact q
    let e := LinearEquiv.ofBijective f bij
    let B := (LinearMap.single K V i).comp (e.symm.toLinearMap.comp (LinearMap.proj j))
    have o (x) : W (G K d V) (-(t:ℤ)) (B x) := hi ▸ ws K i (e.symm (x j))
    refine ⟨B,o,?_,?_,?_⟩
    · intro n x hx hn
      change Pi.single i (e.symm (x j)) = 0
      rw [wt.mp hx j (by omega),map_zero,Pi.single_zero]
    · intro x hx
      have b (v : V i) : B ((L^t) (Pi.single i v)) = Pi.single i v := by
        change Pi.single i (e.symm (e v)) = _
        rw [e.symm_apply_apply]
      simpa only [onlyW hx hi] using b (x i)
    · intro x hx
      have q := (h.power t).act (o x)
      rw [show -(t:ℤ)+t*2=t by omega] at q
      rw [← onlyW q hj]
      apply Eq.trans _ (onlyW hx hj)
      change Pi.single j (e (e.symm (x j))) = _
      rw [e.apply_symm_apply]
  · refine ⟨0,fun x => by simp [W],fun _ _ => rfl,?_,?_⟩
    · intro x hx; simp [outside hx (by omega)]
    · intro x hx; simp [outside hx (by omega)]

lemma telesc (L B : EndK K M) (t : ℕ) :
    L*(∑ a ∈ range t, L^a*B*L^(t-1-a)) - (∑ a ∈ range t, L^a*B*L^(t-1-a))*L =
    L^t*B - B*L^t := by
  rw [Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib]
  let f (a : ℕ) := L^a*B*L^(t-a)
  convert Finset.sum_range_sub f t using 1
  · apply sum_congr rfl
    intro a ha
    have := mem_range.mp ha
    dsimp [f]
    rw [pow_succ',show t-(a+1)=t-1-a by omega,show t-a=t-1-a+1 by omega,pow_succ]
    simp only [mul_assoc]
  · simp [f]

lemma lowering (h : Sh (G K d V) L 2) (hl : IsHardLefschetz L) :
    ∃ F, Sh (G K d V) F (-2) ∧ L*F-F*L = G K d V := by
  choose B b using inverse h hl
  let A (t : ℕ) := ∑ a ∈ range t, L^a*B t*L^(t-1-a)
  refine ⟨∑ t ∈ range (d+1), (t:K) • A t, Sh.sum ?_, ?_⟩
  · intro t _
    have s : Sh (G K d V) (B t) (-2*t) := by
      apply LinearMap.pi_ext
      intro i v
      have q := ws K i v
      simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
        show G K d V _ = _ from q,map_smul,show G K d V _ = _ from (b t).out (Pi.single i v)]
      by_cases e : (i.val:ℤ)-d = t
      · rw [e]; push_cast; module
      simp [(b t).off q e]
    have u : Sh (G K d V) (A t) (-2) := by
      apply Sh.sum
      intro a ha
      have := mem_range.mp ha
      convert ((h.power a).prod s).prod (h.power (t-1-a)) using 1
      omega
    unfold Sh at *
    rw [mul_smul_comm,smul_mul_assoc,smul_comm _ (t:K),← u,smul_sub]
  · rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    have eq (t : ℕ) : L*((t:K) • A t) - ((t:K) • A t)*L = (t:K) • (L^t*B t-B t*L^t) := by
      rw [← telesc,mul_smul_comm,smul_mul_assoc,smul_sub]
    simp only [eq]
    apply LinearMap.pi_ext
    intro i v
    let x := Pi.single i v
    let n : ℤ := i.val-d
    have q : W (G K d V) n x := ws K i v
    have l (t : ℕ) : (L^t) (B t x) = if n = t then x else 0 := by
      split
      · next e => exact (b t).right (e ▸ q)
      · next e => rw [(b t).off q e,map_zero]
    have r (t : ℕ) : B t ((L^t) x) = if n = -(t:ℤ) then x else 0 := by
      split
      · next e => exact (b t).left (e ▸ q)
      · next e => exact (b t).off ((h.power t).act q) (by omega)
    change (∑ t ∈ range (d+1), (t:K) • (L^t*B t-B t*L^t)) x = _
    rw [show G K d V (Pi.single i v) = (n:K) • x from q,LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,l,r]
    rw [sum_eq_single_of_mem n.natAbs (mem_range.mpr (by dsimp [n]; omega))]
    · by_cases e : n = 0
      · simp [e]
      by_cases p : n > 0
      · rw [if_pos (by omega),if_neg (by omega),sub_zero,← Int.cast_natCast,
          show (n.natAbs:ℤ) = n by omega]
      rw [if_neg (by omega),if_pos (by omega),zero_sub,← Int.cast_natCast,
        show (n.natAbs:ℤ) = -n by omega,Int.cast_neg,neg_smul,smul_neg,neg_neg]
    · intro t _ ht
      rw [if_neg (by omega),if_neg (by omega),sub_self,smul_zero]

lemma vanish (h : Sh (G K d V) L 2) (hl : IsHardLefschetz L)
    (s : Sh (G K d V) D (-2)) (c : L*D = D*L) : D = 0 := by
  choose B b using inverse h hl
  have aux (a : ℕ) (n : ℤ) (ha : n ≤ (a:ℤ)-d) (x) (hx : W (G K d V) n x) :
      D x = 0 := by
    induction a using Nat.strong_induction_on generalizing n x with
    | h a ih =>
      by_cases hn : n < -(d:ℤ)
      · rw [outside hx (Or.inl hn),map_zero]
      have cp (t : ℕ) (v) : D ((L^t) v) = (L^t) (D v) :=
        DFunLike.congr_fun ((show Commute L D from c).pow_left t).symm.eq v
      by_cases p : n > 0
      · let t := n.toNat
        have q := (b t).right (show W (G K d V) (t:ℤ) x by convert hx; dsimp [t]; omega)
        rw [← q,cp,ih (a-1) (by omega) _ (by dsimp [t]; omega) _ ((b t).out x),map_zero]
      by_cases ha0 : a = 0
      · exact outside (s.act hx) (by omega)
      let t := (2-n).toNat
      have et : (t:ℤ) = 2-n := by dsimp [t]; omega
      have hy : W (G K d V) ((t+2:ℕ):ℤ) ((L^t) x) := by
        convert (h.power t).act hx using 1; omega
      have r := (b (t+2)).right hy
      have z := congrArg D r
      rw [cp,cp,ih (a-1) (by omega) _ (by omega) _ ((b (t+2)).out _),map_zero] at z
      have w : W (G K d V) (-(t:ℤ)) (D x) := by convert s.act hx using 1; omega
      rw [← (b t).left w,← z,map_zero]
  apply LinearMap.pi_ext
  intro i v
  exact aux i.val _ le_rfl _ (ws K i v)

lemma general (hL : HasDegreePosTwo L) (hl : IsHardLefschetz L) :
    ∃! r : Sl2Rep K (∀ i, V i), r (sl2E K) = L ∧
        r (sl2H K) = G K d V ∧ HasDegreeNegTwo (r (sl2F K)) := by
  have h := pos.mp hL
  obtain ⟨F,s,c⟩ := lowering h hl
  obtain ⟨r,re,rh,rf⟩ := rep h s c
  refine ⟨r,⟨re,rh,rf.symm ▸ neg s⟩,?_⟩
  rintro g ⟨ge,gh,_⟩
  have a : ⁅sl2E K,sl2F K⁆ = sl2H K := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket,LieRing.of_associative_ring_bracket, Matrix.mul_apply,
        Fin.sum_univ_two,sl2E,sl2F,sl2H]
  have z : ⁅sl2H K,sl2F K⁆ = (-2:K) • sl2F K := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket,LieRing.of_associative_ring_bracket, Matrix.mul_apply,
        Fin.sum_univ_two,sl2E,sl2F,sl2H] <;> ring
  have u := congrArg g a
  have w := congrArg g z
  rw [LieHom.map_lie,ge,gh,LieRing.of_associative_ring_bracket] at u
  rw [LieHom.map_lie,gh,map_smul,LieRing.of_associative_ring_bracket] at w
  have gf : g (sl2F K) = F := by
    apply sub_eq_zero.mp
    apply vanish h hl
    · unfold Sh at *
      rw [mul_sub,sub_mul,smul_sub]
      push_cast at s ⊢
      linear_combination (norm := abel) w - s
    · rw [mul_sub,sub_mul]
      linear_combination (norm := abel) u - c
  apply LieHom.ext
  intro x
  rw [expand x]
  simp only [map_add,map_smul,ge,gh,gf,re,rh,rf]

lemma commutePow (h : Sh H E 2) (c : E*F-F*E = H) {n : ℤ} {x : M}
    (hx : W H n x) (t : ℕ) :
    (E^(t+1)) (F x) = F ((E^(t+1)) x) + (((t:K)+1)*((n:K)+t)) • ((E^t) x) := by
  have a (v) : E (F v) = F (E v) + H v :=
    (sub_eq_iff_eq_add.mp (show E (F v)-F (E v)=H v from DFunLike.congr_fun c v)).trans
      (add_comm _ _)
  induction t with
  | zero => simp [a,show H x = _ from hx]
  | succ t ih =>
    rw [pow_succ' E (t+1),Module.End.mul_apply,ih,map_add,a,map_smul,
      show H _ = _ from (h.power (t+1)).act hx]
    simp only [Module.End.mul_apply,← Module.End.mul_apply,← pow_succ']
    push_cast
    module

lemma injW (h : Sh H E 2) (s : Sh H F (-2)) (c : E*F-F*E = H)
    (bound : ∀ (i : ℤ) (x : M), W H i x → i < -(d:ℤ) → x = 0)
    (t : ℕ) (x : M) (hx : W H (-(t:ℤ)) x) (hz : (E^t) x = 0) : x = 0 := by
  by_cases ht : d < t
  · exact bound _ _ hx (by omega)
  have fx : F x = 0 := by
    apply injW h s c bound (t+2) (F x)
    · convert s.act hx using 1; omega
    rw [commutePow h c hx (t+1),pow_succ' E (t+1),pow_succ' E t]
    simp [Module.End.mul_apply,hz]
  suffices ∀ r : ℕ, r ≤ t → (E^r) x = 0 → x = 0 from this t le_rfl hz
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr he
    apply ih (by omega)
    have z := commutePow h c hx r
    rw [fx,map_zero,he,map_zero,zero_add] at z
    apply (smul_eq_zero.mp z.symm).resolve_left
    have ne : (r:K) ≠ (t:K) := by exact_mod_cast (show r ≠ t by omega)
    rw [Int.cast_neg,Int.cast_natCast,neg_add_eq_sub]
    exact mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero r)) (sub_ne_zero.mpr ne)
termination_by d+1-t
decreasing_by omega

lemma hard [∀ i, FiniteDimensional K (V i)]
    (h : Sh (G K d V) L 2) (s : Sh (G K d V) D (-2)) (c : L*D-D*L = G K d V) :
    IsHardLefschetz L := by
  intro k hk
  let t := d-k
  let i : Fin (2*d+1) := ⟨k,by omega⟩
  let j : Fin (2*d+1) := ⟨2*d-k,by omega⟩
  let f : V i →ₗ[K] V j := (LinearMap.proj j).comp ((L^t).comp (LinearMap.single K V i))
  let g : V j →ₗ[K] V i := (LinearMap.proj i).comp ((D^t).comp (LinearMap.single K V j))
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have q : W (G K d V) (-(t:ℤ)) (Pi.single i x) := by
      convert ws K i x using 1; dsimp [t,i]; omega
    have e := onlyW (i := j) ((h.power t).act q) (by dsimp [i,j,t]; omega)
    change Pi.single j (f x) = _ at e
    rw [hx,Pi.single_zero] at e
    have z := injW h s c (d:=d) (fun _ _ w a => outside w (Or.inl a)) t _ q e.symm
    simpa using congrFun z i
  have gi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have q : W (G K d V) (t:ℤ) (Pi.single j x) := by
      convert ws K j x using 1; dsimp [t,j]; omega
    have e := onlyW (i := i) ((s.power t).act q) (by dsimp [i,j,t]; omega)
    change Pi.single i (g x) = _ at e
    rw [hx,Pi.single_zero] at e
    have flip (n : ℤ) (v) : W (-(G K d V)) n v ↔ W (G K d V) (-n) v := by
      simp [W,neg_eq_iff_eq_neg]
    have a : Sh (-(G K d V)) D 2 := by
      unfold Sh at *
      have ss : G K d V * D - D * G K d V = -((↑(2:ℤ):K) • D) := by
        rw [s]; push_cast; module
      rw [← neg_eq_iff_eq_neg.mpr ss]
      ext v i
      simp [Module.End.mul_apply]
      <;> abel
    have b : Sh (-(G K d V)) L (-2) := by
      unfold Sh at *
      have hh : ((↑(-2:ℤ):K) • L) = - (G K d V * L - L * G K d V) := by
        rw [h]; push_cast; module
      rw [hh]
      ext v i
      simp [Module.End.mul_apply]
      <;> abel
    have z := injW a b (by rw [← c,neg_sub]) (d:=d)
      (fun n v w u => outside ((flip n v).mp w) (by omega)) t _
      ((flip (-(t:ℤ)) (Pi.single j x)).mpr (by simpa using q)) e.symm
    simpa using congrFun z j
  change Function.Bijective f
  refine ⟨fi,?_⟩
  have u : Function.Injective (f.comp g) := fi.comp gi
  intro y
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp u y
  exact ⟨g x,hx⟩

variable {m k : ℕ}
abbrev Space (K : Type u) (m k : ℕ) := MinusculeSpace K m k
def ok (a b : Fin m) (I : KSubset m k) := a ∈ I.val ∧ b ∉ I.val
instance (a b : Fin m) (I : KSubset m k) : Decidable (ok a b I) := by unfold ok; infer_instance

def step (a b : Fin m) (I : KSubset m k) (h : ok a b I) : KSubset m k :=
  ⟨insert b (I.val.erase a),by
    rw [card_insert_of_notMem (fun e => h.2 (mem_of_mem_erase e)),
      card_erase_add_one h.1,I.property]⟩

lemma memStep {a b : Fin m} {I : KSubset m k} {h : ok a b I} {x : Fin m} :
    x ∈ (step a b I h).val ↔ x = b ∨ x ≠ a ∧ x ∈ I.val := by simp [step]

variable (K)
def move (a b : Fin m) : Module.End K (Space K m k) :=
  ∑ I : KSubset m k, if h : ok a b I then
    (LinearMap.single K (fun _ : KSubset m k => K) (step a b I h)).comp (LinearMap.proj I)
    else 0

lemma mv (a b : Fin m) (I : KSubset m k) (x : K) :
    move K a b (Pi.single I x) =
      if h : ok a b I then Pi.single (step a b I h) x else 0 := by
  unfold move
  rw [LinearMap.sum_apply,sum_eq_single I]
  · split <;> simp
  · intro J _ ne
    split <;> simp [Pi.single_eq_of_ne ne]
  · simp

lemma disj (a b c d : Fin m) (ha : a ≠ d) (hb : b ≠ c) :
    Commute (move (k:=k) K a b) (move K c d) := by
  change _ * _ = _ * _
  apply LinearMap.pi_ext
  intro I x
  simp only [Module.End.mul_apply,mv]
  split <;> split <;> simp only [mv,map_zero]
  all_goals
    repeat' split
    all_goals
      first
      | rfl
      | apply congrArg (fun J => Pi.single J x)
        apply Subtype.ext
        ext z
        simp only [memStep]
        grind [ok,memStep]
      | grind [ok,memStep]

def occ (a : Fin m) (I : KSubset m k) : K := if a ∈ I.val then 1 else 0

lemma back (a b : Fin m) (I : KSubset m k) (x : K) :
    move K a b (move K b a (Pi.single I x)) =
     if ok b a I then Pi.single I x else 0 := by
  rw [mv]
  split
  · next h =>
      have ne : a ≠ b := by grind [ok]
      have r : ok a b (step b a I h) := by simp [ok,memStep,ne.symm]
      rw [mv,dif_pos r]
      apply congrArg (fun J => Pi.single J x)
      apply Subtype.ext
      ext z
      simp only [memStep]
      grind [ok]
  · rw [map_zero]

variable {n : ℕ}
def up (i : Fin n) : Module.End K (Space K (n+1) k) := move K i.castSucc i.succ
def down (i : Fin n) : Module.End K (Space K (n+1) k) := move K i.succ i.castSucc
def coef (m i : ℕ) : K := (i:K)*((m:K)-i)

lemma raising : principalE K (n+1) k = ∑ i : Fin n, up K i := by
  apply LinearMap.pi_ext
  intro I x
  funext J
  have a : principalE K (n+1) k (Pi.single I x) J = pieriMatrix K (n+1) k I J * x := by
    change (∑ A, pieriMatrix K (n+1) k A J * (Pi.single I x : Space K (n+1) k) A) = _
    simp [Pi.single_apply]
  rw [a,LinearMap.sum_apply,Finset.sum_apply]
  unfold pieriMatrix
  split
  · next h =>
      obtain ⟨i,hi,ha,hb,hj⟩ := h
      let p : Fin n := ⟨i.val,by omega⟩
      have v : ok p.castSucc p.succ I := ⟨ha,hb⟩
      have e : J = step _ _ _ v := Subtype.ext hj
      rw [sum_eq_single p]
      · simp [up,mv,dif_pos v,e]
      · intro q _ ne
        unfold up
        rw [mv]
        split
        · next w =>
            apply Pi.single_eq_of_ne
            intro eq
            have u : q.castSucc ∈ J.val := by
              rw [e,memStep]
              exact Or.inr ⟨by simpa using ne,w.1⟩
            rw [eq,memStep] at u
            simp at u
            have := congrArg Fin.val u
            simp at this
        · rfl
      · simp
  · next h =>
      rw [zero_mul]
      symm
      apply sum_eq_zero
      intro i _
      unfold up
      rw [mv]
      split
      · next w =>
          apply Pi.single_eq_of_ne
          intro eq
          exact h ⟨i.castSucc,i.succ.isLt,w.1,w.2,congrArg Subtype.val eq⟩
      · rfl

lemma falling : principalF K (n+1) k =
    ∑ i : Fin n, coef K (n+1) i.succ.val • down K i := by
  apply LinearMap.pi_ext
  intro I x
  funext J
  have a : principalF K (n+1) k (Pi.single I x) J = principalFMatrix K (n+1) k I J * x := by
    change (∑ A, principalFMatrix K (n+1) k A J * (Pi.single I x : Space K (n+1) k) A) = _
    simp [Pi.single_apply]
  rw [a,LinearMap.sum_apply,Finset.sum_apply]
  unfold principalFMatrix
  conv_lhs =>
    arg 1
    lhs
    rw [← show univ.filter (fun i => i ∈ I.val) = I.val by ext; simp]
  rw [sum_filter,Fin.sum_univ_succ]
  rw [dif_neg (show ¬ 0 < (0:Fin (n+1)).val by simp),ite_self,zero_add,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have sub : (⟨i.succ.val-1,by omega⟩ : Fin (n+1)) = i.castSucc := rfl
  have eq : ((i.succ.val * (n+1-i.succ.val) : ℕ) : K) = coef K (n+1) i.succ.val := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]; rfl
  rw [dif_pos (show 0 < i.succ.val by simp)]
  simp only [sub,eq,LinearMap.smul_apply,
    Pi.smul_apply,smul_eq_mul,down,mv]
  by_cases w : ok i.succ i.castSucc I
  · rw [dif_pos w,if_pos w.1]
    simp [Pi.single_apply,Subtype.ext_iff,step,w.2,ite_mul,mul_ite]
  rw [dif_neg w]
  simp only [Pi.zero_apply,mul_zero]
  split_ifs <;> grind [ok]


lemma hw (I : KSubset m k) (x : K) :
    principalH K m k (Pi.single I x) = (principalHWeight I : K) • (Pi.single I x : Space K m k) := by
  funext J
  by_cases e : J = I
  · subst J; rfl
  change (principalHWeight J : K) • (Pi.single I x : Space K m k) J = _
  simp [Pi.single_eq_of_ne e]

lemma shiftMove (a b : Fin m) :
    Sh (principalH K m k) (move K a b) (2*((b.val:ℤ)-a.val)) := by
  apply LinearMap.pi_ext
  intro I x
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,hw,map_smul,mv]
  split
  · next h =>
      have e : principalHWeight (step a b I h) - principalHWeight I =
          2*((b.val:ℤ)-a.val) := by
        unfold principalHWeight step
        dsimp
        rw [sum_insert (fun u => h.2 (mem_of_mem_erase u)),sum_erase_eq_sub h.1]
        ring
      rw [hw,← sub_smul,← Int.cast_sub,e]
  · simp

lemma weightSum (I : KSubset (n+1) k) :
    (principalHWeight I : K) =
    ∑ i : Fin n, coef K (n+1) i.succ.val * (occ K i.succ I - occ K i.castSucc I) := by
  let f (i : Fin (n+1)) := coef K (n+1) i.val * occ K i I
  let g (i : Fin (n+1)) := coef K (n+1) (i.val+1) * occ K i I
  have a : (principalHWeight I : K) = ∑ i, (f i - g i) := by
    unfold principalHWeight
    rw [Int.cast_sum]
    conv_lhs =>
      lhs
      rw [← show univ.filter (fun i => i ∈ I.val) = I.val by ext; simp]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ I.val <;> simp [h,f,g,coef,occ] <;> ring
  rw [a,sum_sub_distrib,Fin.sum_univ_succ f,Fin.sum_univ_castSucc g,
    show f 0 = 0 by simp [f,coef],show g (Fin.last n) = 0 by simp [g,coef],
    zero_add,add_zero,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sub]
  rfl

lemma bracket : principalE K (n+1) k * principalF K (n+1) k -
    principalF K (n+1) k * principalE K (n+1) k = principalH K (n+1) k := by
  rw [raising,falling,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  have e (i : Fin n) :
      (∑ j : Fin n, up (k:=k) K j) * (coef K (n+1) i.succ.val • down K i) -
      (coef K (n+1) i.succ.val • down K i) * (∑ j : Fin n, up K j) =
      coef K (n+1) i.succ.val • (up K i * down K i - down K i * up K i) := by
    rw [Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,sum_eq_single i]
    · rw [mul_smul_comm,smul_mul_assoc,smul_sub]
    · intro j _ ne
      rw [mul_smul_comm,smul_mul_assoc,sub_eq_zero]
      exact congrArg _ (disj K j.castSucc j.succ i.succ i.castSucc
        (by simpa using ne) (by simpa using ne)).eq
    · simp
  simp only [e]
  apply LinearMap.pi_ext
  intro I x
  rw [hw,weightSum,Finset.sum_smul,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,up,down,back,mul_smul]
  by_cases a : i.succ ∈ I.val <;> by_cases b : i.castSucc ∈ I.val <;>
    simp [occ,ok,a,b]

lemma triples (m k : ℕ) :
    Sh (principalH K m k) (principalE K m k) 2 ∧
    Sh (principalH K m k) (principalF K m k) (-2) ∧
    principalE K m k * principalF K m k - principalF K m k * principalE K m k =
    principalH K m k := by
  cases m with
  | zero =>
    have e : principalE K 0 k = 0 := by
      ext v I
      simp [principalE,pieriMatrix]
    have f : principalF K 0 k = 0 := by
      ext v I
      simp [principalF,principalFMatrix]
    have g : principalH K 0 k = 0 := by
      ext v I
      have z : I.val = ∅ := by ext i; exact Fin.elim0 i
      simp [principalH,principalHWeight,z]
    simp [e,f,g,Sh]
  | succ n =>
    refine ⟨?_,?_,bracket K⟩
    · rw [raising]
      apply Sh.sum
      intro i _
      unfold up
      convert shiftMove K i.castSucc i.succ using 1
      simp
    · rw [falling]
      apply Sh.sum
      intro i _
      have h : Sh (principalH K (n+1) k) (down K i) (-2) := by
        unfold down
        convert shiftMove K i.succ i.castSucc using 1
        simp
      unfold Sh at *
      rw [mul_smul_comm,smul_mul_assoc,smul_comm _ (coef K _ _),← h,smul_sub]

lemma low (f : Fin k → Fin m) (hf : StrictMono f) (i : Fin k) : i.val ≤ (f i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
   induction i using Fin.induction with
   | zero => simp
   | succ i ih =>
    have h := hf (show i.castSucc < i.succ by simp)
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

lemma degree (hk : k ≤ m) (I : KSubset m k) :
    schubertDeg I < 2*(k*(m-k))+1 ∧
    (schubertDeg I:ℤ) - (k*(m-k):ℕ) = principalHWeight I := by
  let f := I.val.orderEmbOfFin I.property
  have a : (∑ i ∈ I.val, i.val) = ∑ i : Fin k, (f i).val := by
    rw [← sum_attach]
    exact (Equiv.sum_comp (I.val.orderIsoOfFin I.property).toEquiv
      (fun i : I.val => i.val.val)).symm
  have b : (∑ i : Fin k, i.val) = k*(k-1)/2 := by
    rw [← sum_range_id,← Fin.sum_univ_eq_sum_range]
  have lo : k*(k-1)/2 ≤ ∑ i ∈ I.val, i.val := by
    rw [a,← b]
    exact sum_le_sum fun i _ => low f f.strictMono i
  have hi : (∑ i ∈ I.val, i.val) ≤ k*(k-1)/2+k*(m-k) := by
    rw [a,← b]
    have e : k*(m-k) = ∑ _ : Fin k, (m-k) := by simp
    rw [e,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := low (fun j => (f j.rev).rev) (fun _ _ h => Fin.rev_lt_rev.mpr
      (f.strictMono (Fin.rev_lt_rev.mpr h))) i.rev
    simp only [Fin.rev_rev,Fin.val_rev] at h
    omega
  unfold schubertDeg principalHWeight
  constructor
  · omega
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,I.property,nsmul_eq_mul,← Nat.cast_sum]
  have e : (↑(k*(k-1)/2:ℕ):ℤ)*2 = (k:ℤ)*(k-1) := by
    rw [← sum_range_id]
    have eq := congrArg (Nat.cast : ℕ → ℤ) (sum_range_id_mul_two k)
    cases k <;> simp_all only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero, Nat.succ_sub_one,
      Nat.cast_succ,add_sub_cancel_right, zero_mul] <;> omega
  rw [Nat.cast_mul,Nat.cast_sub lo,Nat.cast_mul,Nat.cast_sub hk]
  push_cast at *
  linarith

abbrev Coh (K : Type u) (m k : ℕ) :=
  ∀ j : Fin (2*(k*(m-k))+1), GrassmannCohomDeg K m k j

def phi (hk : k ≤ m) : Coh K m k ≃ₗ[K] Space K m k where
  toFun v I := v ⟨schubertDeg I,(degree hk I).1⟩ ⟨I,rfl⟩
  invFun v _ I := v I.val
  left_inv v := by
    funext j I
    rcases j with ⟨j,hj⟩
    rcases I with ⟨I,e⟩
    dsimp at e
    subst j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K}
lemma transport {N : Type u} [AddCommGroup N] [Module K N] (p : N ≃ₗ[K] M)
    (h : Sh H E 2) (s : Sh H F (-2)) (c : E*F-F*E=H) :
    Sh (p.symm.conj H) (p.symm.conj E) 2 ∧
    Sh (p.symm.conj H) (p.symm.conj F) (-2) ∧
    p.symm.conj E * p.symm.conj F - p.symm.conj F * p.symm.conj E = p.symm.conj H := by
  have a (A B : EndK K M) : p.symm.conj (A*B) = p.symm.conj A * p.symm.conj B := by
    ext x
    simp [Module.End.mul_apply]
  unfold Sh at *
  exact ⟨by rw [← a,← a,← map_sub,h,map_smul],by rw [← a,← a,← map_sub,s,map_smul],
    by rw [← a,← a,← map_sub,c]⟩

lemma grading (hk : k ≤ m) :
    (phi K hk).symm.conj (principalH K m k) =
    G K (k*(m-k)) (GrassmannCohomDeg K m k) := by
  apply LinearMap.ext
  intro v
  apply (phi K hk).injective
  simp only [LinearEquiv.conj_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
  funext I
  change (principalHWeight I : K) • _ =
    (((schubertDeg I:ℤ)-(k*(m-k):ℕ):ℤ):K) • ((phi K hk) v I)
  rw [(degree hk I).2]
  rfl

end
end Lef

open Lef

theorem OMA.solution : type_of% @OMA.S_mo_395301.main := by
  intro K _ _
  constructor
  · intro d V _ _ L h hl
    exact general h hl
  intro m k hk
  let p := phi K hk
  let L := p.symm.conj (principalE K m k)
  let D := p.symm.conj (principalF K m k)
  obtain ⟨h,s,c⟩ := triples K m k
  obtain ⟨r,re,rh,rf⟩ := rep h s c
  have t := transport p h s c
  have g : p.symm.conj (principalH K m k) =
      gradingOp K (k*(m-k)) (GrassmannCohomDeg K m k) := grading hk
  rw [g] at t
  obtain ⟨a,b,e⟩ := t
  obtain ⟨l,le,lh,lf⟩ := rep a b e
  refine ⟨L,l,r,p,pos.mpr a,hard a b e,le,lh,?_,re,rh,rf,?_⟩
  · rw [lf]
    exact neg b
  · intro x v
    have eq : l x = p.symm.conj (r x) := by
      rw [expand x]
      simp only [map_add,map_smul,le,lh,lf,re,rh,rf,g]
    rw [eq]
    simp
