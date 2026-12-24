import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1
import Mathlib

open scoped Classical
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

namespace PCCBound
section CompactAbbrevs
variable {n : ℕ} {G : SimpleGraph (Fin n)}
abbrev _P (G : SimpleGraph (Fin n)) := Equiv.Perm G.Dart
abbrev _D3 (G : SimpleGraph (Fin n)) := ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v)
abbrev _HR (rot : Equiv.Perm G.Dart) := ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst
abbrev _HF (rot : Equiv.Perm G.Dart) := ∀ d : G.Dart, 3 ≤ faceSize rot d
abbrev _HP (rot : Equiv.Perm G.Dart) := ∀ v : Fin n, 0 < curvature rot v
abbrev _fs {n : ℕ} {G : SimpleGraph (Fin n)} := @faceSuccessor n G
noncomputable abbrev _fz {n : ℕ} {G : SimpleGraph (Fin n)} := @faceSize n G
lemma _mF {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} : a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter
lemma _mI {α β : Type*} [DecidableEq β] {f : α → β} {s : Finset α} {b : β} : b ∈ s.image f ↔ ∃ a ∈ s, f a = b := Finset.mem_image
lemma _mU {α : Type*} [Fintype α] (a : α) : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
lemma _mS {α : Type*} [DecidableEq α] {a b : α} : a ∈ ({b} : Finset α) ↔ a = b := Finset.mem_singleton
lemma _mB {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {b : β} : b ∈ s.biUnion t ↔ ∃ a ∈ s, b ∈ t a := Finset.mem_biUnion
lemma _mN {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} : a ∈ insert b s ↔ a = b ∨ a ∈ s := Finset.mem_insert
lemma _mV {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union
lemma _mR {n m : ℕ} : m ∈ Finset.range n ↔ m < n := Finset.mem_range
lemma _iS {α : Type*} (f : α → α) (n : ℕ) (a : α) : f^[n + 1] a = f (f^[n] a) := Function.iterate_succ_apply' f n a
lemma _bA (a b : Bool) : ((a && b) = true) = (a = true ∧ b = true) := Bool.and_eq_true a b
lemma _bO (a b : Bool) : ((a || b) = true) = (a = true ∨ b = true) := Bool.or_eq_true a b
lemma _bE {α : Type*} [BEq α] [LawfulBEq α] {a b : α} : (a == b) = true ↔ a = b := beq_iff_eq
lemma _lC {α : Type*} {a b : α} {l : List α} : a ∈ b :: l ↔ a = b ∨ a ∈ l := List.mem_cons
lemma _lN {α : Type*} {a : α} : ¬a ∈ ([] : List α) := List.not_mem_nil
end CompactAbbrevs
section BasicMap
variable {n : ℕ} {G : SimpleGraph (Fin n)}
instance {n : ℕ} {G : SimpleGraph (Fin n)} : Finite G.Dart :=
 Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)
abbrev qR (rot : _P G) : Type :=
 Quot (_fs rot).SameCycle
def qy (rot : _P G) (d : G.Dart) : qR rot :=
 Quot.mk _ d
lemma wC (rot : _P G) (d : G.Dart) :
  _fs rot d = rot d.symm := rfl
lemma wF (rot : _P G) (d e : G.Dart) :
  qy rot d = qy rot e ↔ (_fs rot).SameCycle d e :=
 (Quot.eq (r := (_fs rot).SameCycle)).trans <| by
  constructor
  .
   intro h
   exact h.rec (fun _ _ hxy => hxy) (fun _ => Equiv.Perm.SameCycle.refl _ _)
    (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
  . exact Relation.EqvGen.rel _ _
lemma zX (rot : _P G) (d : G.Dart) :
  qy rot (_fs rot d) = qy rot d := by
 rw[wF]
 exact ⟨-1,by simp⟩
lemma zg (rot : _P G) (d : G.Dart) (k : ℕ) :
  qy rot ((_fs rot)^[k] d) = qy rot d := by
 induction k with
 | zero => rfl
 | succ k ih =>
  rw[Function.iterate_succ_apply',zX,ih]
lemma zA (rot : _P G) (d : G.Dart) :
  qy rot (rot d) = qy rot d.symm := by
 have h : rot d = _fs rot d.symm := by
  simp [wC]
 rw[h,zX]
lemma j3 (rot : _P G) {d e : G.Dart}
  (h : qy rot d = qy rot e) :
  _fz rot d = _fz rot e := by
 have hsc : (_fs rot).SameCycle d e := (wF rot d e).mp h
 unfold _fz faceSize
 refine Nat.card_congr ?_
 exact
  {
   toFun := fun ⟨x,hx⟩ => ⟨x,hsc.symm.trans hx⟩
   invFun := fun ⟨x,hx⟩ => ⟨x,hsc.trans hx⟩
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
lemma qo (rot : _P G) (d : G.Dart) :
  _fz rot (_fs rot d) = _fz rot d :=
 j3 rot (zX rot d)
lemma wg (rot : _P G) (d : G.Dart) (k : ℕ) :
  _fz rot ((_fs rot)^[k] d) = _fz rot d :=
 j3 rot (zg rot d k)
lemma qh (rot : _P G) (d : G.Dart) :
  _fz rot (rot d) = _fz rot d.symm :=
 j3 rot (zA rot d)
lemma yd (rot : _P G) (d : G.Dart) :
  0 < _fz rot d := by
 unfold _fz faceSize
 have : Nonempty {e : G.Dart // (_fs rot).SameCycle d e} :=
  ⟨⟨d,Equiv.Perm.SameCycle.refl _ d⟩⟩
 exact Nat.card_pos
lemma j6 (rot : _P G) (d : G.Dart) :
  _fz rot d = by
   classical
   exact (Finset.univ.filter (fun e : G.Dart => qy rot e = qy rot d)).card := by
 classical
 unfold _fz faceSize
 rw[Nat.card_eq_fintype_card,Fintype.card_subtype]
 congr 1
 ext e
 simp only[_mF,_mU,true_and]
 rw[wF]
 exact ⟨fun h => h.symm,fun h => h.symm⟩
lemma zs [DecidableRel G.Adj] (v : Fin n) :
  (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
 classical
 rw[Nat.card_eq_fintype_card]
 have h1 : (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card =
   Fintype.card {d : G.Dart // d.fst = v} := (Fintype.card_subtype _).symm
 rw[h1]
 refine Fintype.card_congr ?_
 exact
  {
   toFun := fun ⟨d,hd⟩ => ⟨d.snd,hd ▸ d.adj⟩
   invFun := fun ⟨w,hw⟩ => ⟨⟨(v,w),hw⟩,rfl⟩
   left_inv := fun ⟨⟨⟨a,b⟩,hab⟩,hd⟩ => by
    subst hd
    rfl
   right_inv := fun ⟨w,hw⟩ => rfl }
lemma wG :
  ∑ v : Fin n,Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet := by
 classical
 have hdeg : ∀ v : Fin n,Nat.card (G.neighborSet v) = G.degree v := by
  intro v
  rw[Nat.card_eq_fintype_card,← SimpleGraph.card_neighborFinset_eq_degree]
  simp [SimpleGraph.neighborFinset]
 have hedge : Nat.card G.edgeSet = G.edgeFinset.card := by
  rw[Nat.card_eq_fintype_card]
  simp [SimpleGraph.edgeFinset]
 simp_rw[hdeg,hedge]
 exact G.sum_degrees_eq_twice_card_edges
lemma jh (rot : _P G) :
  (by classical exact ∑ d : G.Dart,(_fz rot d : ℚ)⁻¹) = (Nat.card (qR rot) : ℚ) := by
 classical
 let _ : Fintype (qR rot) := Fintype.ofFinite (qR rot)
 rw[Nat.card_eq_fintype_card]
 have hpart :
   ∑ d : G.Dart,(_fz rot d : ℚ)⁻¹ =
   ∑ f : qR rot,∑ d ∈ Finset.univ.filter (fun d : G.Dart => qy rot d = f),
    (_fz rot d : ℚ)⁻¹ := by
  rw[← Finset.sum_fiberwise_of_maps_to (g := qy rot)
   (fun _ _ => _mU _)]
 rw[hpart]
 have hterm : ∀ f : qR rot,
   ∑ d ∈ Finset.univ.filter (fun d : G.Dart => qy rot d = f),
    (_fz rot d : ℚ)⁻¹ = 1 := by
  intro f
  obtain ⟨d₀,rfl⟩ := Quot.exists_rep f
  change ∑ d ∈ Finset.univ.filter (fun d : G.Dart => qy rot d = qy rot d₀),
   (_fz rot d : ℚ)⁻¹ = 1
  have hcard_pos :
    0 < (Finset.univ.filter (fun d : G.Dart => qy rot d = qy rot d₀)).card :=
   Finset.card_pos.mpr ⟨d₀,by simp⟩
  have hconst : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => qy rot d = qy rot d₀),
    (_fz rot d : ℚ)⁻¹ =
     ((Finset.univ.filter (fun e : G.Dart => qy rot e = qy rot d₀)).card : ℚ)⁻¹ := by
   intro d hd
   rw[_mF] at hd
   rw[j6,hd.2]
  rw[Finset.sum_congr rfl hconst,Finset.sum_const,nsmul_eq_mul]
  have hne :
    ((Finset.univ.filter (fun e : G.Dart => qy rot e = qy rot d₀)).card : ℚ) ≠ 0 := by
   exact_mod_cast hcard_pos.ne'
  exact mul_inv_cancel₀ hne
 simp_rw[hterm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
theorem ji (rot : _P G)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2) :
  ∑ v : Fin n,curvature rot v = 2 := by
 classical
 have hcurv : ∀ v : Fin n,curvature rot v =
   1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
   ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),(_fz rot d : ℚ)⁻¹ := by
  intro v
  simp only[curvature]
 simp_rw[hcurv,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
  Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hdeg_sum :
   ∑ v : Fin n,(Nat.card (G.neighborSet v) : ℚ) / 2 = (Nat.card G.edgeSet : ℚ) := by
  rw[← Finset.sum_div]
  have h2 := wG (G := G)
  have h2q : (∑ v : Fin n,(Nat.card (G.neighborSet v) : ℚ)) = 2 * (Nat.card G.edgeSet : ℚ) := by
   exact_mod_cast h2
  rw[h2q]
  ring
 have hdart_sum :
   ∑ v : Fin n,∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
    (_fz rot d : ℚ)⁻¹ = (Nat.card (qR rot) : ℚ) := by
  rw[Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst)
   (fun _ _ => _mU _)]
  exact jh rot
 rw[hdeg_sum,hdart_sum]
 have heq : (n : ℚ) + (Nat.card (qR rot) : ℚ) = (Nat.card G.edgeSet : ℚ) + 2 := by
  exact_mod_cast zE
 linarith
theorem yn (rot : _P G)
  (qA : _HF rot)
  (qv : _HP rot) (v : Fin n) :
  Nat.card (G.neighborSet v) <= 5 := by
 classical
 have hv := qv v
 simp only[curvature] at hv
 have hsum_le :
   ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),(_fz rot d : ℚ)⁻¹ <=
   (Nat.card (G.neighborSet v) : ℚ) / 3 := by
  have hterm : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
    (_fz rot d : ℚ)⁻¹ <= (3 : ℚ)⁻¹ := by
   intro d _
   have h3 : (3 : ℚ) <= (_fz rot d : ℚ) := by exact_mod_cast qA d
   exact inv_anti₀ (by norm_num) h3
  calc
   ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),(_fz rot d : ℚ)⁻¹
    <= ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),(3 : ℚ)⁻¹ :=
     Finset.sum_le_sum hterm
   _ = ((Finset.univ.filter (fun d : G.Dart => d.fst = v)).card : ℚ) * (3 : ℚ)⁻¹ := by
     rw[Finset.sum_const,nsmul_eq_mul]
   _ = (Nat.card (G.neighborSet v) : ℚ) / 3 := by
     rw[zs,div_eq_mul_inv]
 have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
 have hnat : Nat.card (G.neighborSet v) < 6 := by exact_mod_cast hlt
 omega
lemma qx (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  (rot d).fst = d.fst :=
 ((q1 d (rot d)).mp ⟨1,by simp⟩).symm
lemma w6 (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) (k : ℕ) :
  (rot^[k] d).fst = d.fst := by
 induction k with
 | zero => rfl
 | succ k ih => rw[Function.iterate_succ_apply',qx rot q1,ih]
lemma qS (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  (_fs rot d).fst = d.snd := by
 rw[wC,qx rot q1]
 rfl
lemma y5 {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
  x ∈ Function.periodicPts σ := by
 obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => σ^[k] x)
 rcases lt_or_gt_of_ne hne with hlt | hgt
 .
  refine ⟨j - i,by omega,?_⟩
  have h1 : σ^[i] (σ^[j - i] x) = σ^[i] x := by
   rw[← Function.iterate_add_apply,show i + (j - i) = j by omega]
   exact hij.symm
  exact (σ.injective.iterate i) h1
 .
  refine ⟨i - j,by omega,?_⟩
  have h1 : σ^[j] (σ^[i - j] x) = σ^[j] x := by
   rw[← Function.iterate_add_apply,show j + (i - j) = i by omega]
   exact hij
  exact (σ.injective.iterate j) h1
lemma wD {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
  Nat.card {y : α // σ.SameCycle x y} = Function.minimalPeriod σ x := by
 classical
 let _ : Fintype α := Fintype.ofFinite α
 rw[Nat.card_eq_fintype_card]
 have qv : 0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (y5 σ x)
 refine (Fintype.card_congr ?_).symm.trans (Fintype.card_fin _)
 refine Equiv.ofBijective (fun k : Fin (Function.minimalPeriod σ x) =>
  (⟨σ^[k.val] x,⟨(k.val : ℤ),by rw[zpow_natCast,Equiv.Perm.coe_pow]⟩⟩ :
   {y : α // σ.SameCycle x y})) ⟨?_,?_⟩
 .
  intro i j hij
  have hval : σ^[i.val] x = σ^[j.val] x := congrArg Subtype.val hij
  have heq := Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hval
  exact Fin.ext heq
 .
  rintro ⟨y,k,rfl⟩
  let p := Function.minimalPeriod σ x
  have hp : 0 < p := qv
  have hmod : (k % (p : ℤ)).toNat < p := by
   have h1 : 0 <= k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.ne')
   have h2 : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hp)
   omega
  refine ⟨⟨(k % (p : ℤ)).toNat,hmod⟩,Subtype.ext ?_⟩
  have hper : (σ ^ (p : ℤ)) x = x := by
   rw[zpow_natCast,Equiv.Perm.coe_pow]
   exact Function.iterate_minimalPeriod
  have hdiv : k = k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) := by
   linarith [Int.emod_add_mul_ediv k (p : ℤ)]
  have hnn : 0 <= k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.ne')
  have hcast : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
  change σ^[(k % (p : ℤ)).toNat] x = (σ ^ k) x
  rw[← Equiv.Perm.coe_pow,← zpow_natCast,hcast]
  have hq : ∀ m : ℤ,(σ ^ ((p : ℤ) * m)) x = x := by
   intro m
   rw[zpow_mul]
   have : ∀ (t : ℤ),((σ ^ (p : ℤ)) ^ t) x = x := by
    intro t
    induction t using Int.induction_on with
    | zero => simp
    | succ n ih =>
     rw[zpow_add,zpow_one,Equiv.Perm.mul_apply,hper,ih]
    | pred n ih =>
     rw[zpow_sub,zpow_one,Equiv.Perm.mul_apply]
     have hinv : ((σ ^ (p : ℤ))⁻¹ : Equiv.Perm α) x = x := by
      have := congrArg (⇑((σ ^ (p : ℤ))⁻¹ : Equiv.Perm α)) hper
      simpa using this.symm
     rw[hinv,ih]
   exact this m
  conv_rhs => rw[hdiv,zpow_add,Equiv.Perm.mul_apply,hq]
lemma we (rot : _P G) (d : G.Dart) :
  _fz rot d = Function.minimalPeriod (_fs rot) d :=
 wD (_fs rot) d
lemma wh (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  Function.minimalPeriod rot d = Nat.card (G.neighborSet d.fst) := by
 classical
 rw[← wD rot d,← zs d.fst,
  Nat.card_eq_fintype_card,Fintype.card_subtype]
 congr 1
 ext e
 simp only[_mF,_mU,true_and]
 rw[q1 d e]
 exact eq_comm
end BasicMap
section AdmissibleArithmetic
theorem ye {n : ℕ} {G : SimpleGraph (Fin n)} (rot : _P G)
  (q7 : _D3 G)
  (qA : _HF rot)
  (qv : _HP rot)
  {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) (hfst : d₁.fst = d₂.fst)
  (h1 : 12 <= _fz rot d₁) (h2 : 12 <= _fz rot d₂) : False := by
 classical
 set v := d₁.fst
 set S := Finset.univ.filter (fun d : G.Dart => d.fst = v)
 have hd1 : d₁ ∈ S := by simp [S,v]
 have hd2 : d₂ ∈ S := by simp [S,v,hfst]
 have hsub : ({d₁,d₂} : Finset G.Dart) ⊆ S := by
  intro x hx
  simp only[_mN,_mS] at hx
  rcases hx with rfl | rfl <;> assumption
 have hS_card : S.card = Nat.card (G.neighborSet v) := zs v
 have hsplit : ∑ d ∈ S,(_fz rot d : ℚ)⁻¹ =
   (_fz rot d₁ : ℚ)⁻¹ + (_fz rot d₂ : ℚ)⁻¹ +
   ∑ d ∈ S \ {d₁,d₂},(_fz rot d : ℚ)⁻¹ := by
  rw[← Finset.sum_sdiff hsub,Finset.sum_pair hne]
  ring
 have hrest : ∑ d ∈ S \ {d₁,d₂},(_fz rot d : ℚ)⁻¹ <=
   ((S.card - 2 : ℕ) : ℚ) / 3 := by
  calc
   ∑ d ∈ S \ {d₁,d₂},(_fz rot d : ℚ)⁻¹
    <= ∑ _d ∈ S \ {d₁,d₂},(3 : ℚ)⁻¹ := Finset.sum_le_sum fun d _ =>
      inv_anti₀ (by norm_num) (by exact_mod_cast qA d)
   _ = ((S \ {d₁,d₂}).card : ℚ) * (3 : ℚ)⁻¹ := by rw[Finset.sum_const,nsmul_eq_mul]
   _ = ((S.card - 2 : ℕ) : ℚ) / 3 := by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hne,div_eq_mul_inv]
 have h1' : (_fz rot d₁ : ℚ)⁻¹ <= (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h1)
 have h2' : (_fz rot d₂ : ℚ)⁻¹ <= (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h2)
 have hcard_ge : 3 <= S.card := by rw[hS_card];exact q7 v
 have hsub_cast : ((S.card - 2 : ℕ) : ℚ) = (S.card : ℚ) - 2 := by
  have : 2 <= S.card := by omega
  exact Nat.cast_sub this
 have hcurv := qv v
 simp only[curvature] at hcurv
 have hsum_eq : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),(_fz rot d : ℚ)⁻¹ =
   ∑ d ∈ S,(_fz rot d : ℚ)⁻¹ := rfl
 rw[hsum_eq,hsplit,← hS_card] at hcurv
 rw[hsub_cast] at hrest
 have hS3 : (3 : ℚ) <= (S.card : ℚ) := by exact_mod_cast hcard_ge
 linarith
theorem jM {n : ℕ} {G : SimpleGraph (Fin n)} (rot : _P G)
  (q7 : _D3 G)
  (qA : _HF rot)
  (qv : _HP rot)
  {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) (hfst : d₁.fst = d₂.fst)
  (h1 : 6 <= _fz rot d₁) (h2 : 6 <= _fz rot d₂) :
  Nat.card (G.neighborSet d₁.fst) = 3 := by
 classical
 set v := d₁.fst
 set S := Finset.univ.filter (fun d : G.Dart => d.fst = v)
 have hsub : ({d₁,d₂} : Finset G.Dart) ⊆ S := by
  intro x hx
  simp only[_mN,_mS] at hx
  rcases hx with rfl | rfl <;> simp [S,v,hfst]
 have hS_card : S.card = Nat.card (G.neighborSet v) := zs v
 have hsplit : ∑ d ∈ S,(_fz rot d : ℚ)⁻¹ =
   (_fz rot d₁ : ℚ)⁻¹ + (_fz rot d₂ : ℚ)⁻¹ +
   ∑ d ∈ S \ {d₁,d₂},(_fz rot d : ℚ)⁻¹ := by
  rw[← Finset.sum_sdiff hsub,Finset.sum_pair hne]
  ring
 have hrest : ∑ d ∈ S \ {d₁,d₂},(_fz rot d : ℚ)⁻¹ <=
   ((S.card - 2 : ℕ) : ℚ) / 3 := by
  calc
   ∑ d ∈ S \ {d₁,d₂},(_fz rot d : ℚ)⁻¹
    <= ∑ _d ∈ S \ {d₁,d₂},(3 : ℚ)⁻¹ := Finset.sum_le_sum fun d _ =>
      inv_anti₀ (by norm_num) (by exact_mod_cast qA d)
   _ = ((S \ {d₁,d₂}).card : ℚ) * (3 : ℚ)⁻¹ := by rw[Finset.sum_const,nsmul_eq_mul]
   _ = ((S.card - 2 : ℕ) : ℚ) / 3 := by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hne,div_eq_mul_inv]
 have h1' : (_fz rot d₁ : ℚ)⁻¹ <= (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h1)
 have h2' : (_fz rot d₂ : ℚ)⁻¹ <= (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h2)
 have hcard_ge : 3 <= S.card := by rw[hS_card];exact q7 v
 have hsub_cast : ((S.card - 2 : ℕ) : ℚ) = (S.card : ℚ) - 2 := by
  have : 2 <= S.card := by omega
  exact Nat.cast_sub this
 have hcurv := qv v
 simp only[curvature] at hcurv
 change 0 < 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 + ∑ d ∈ S,(_fz rot d : ℚ)⁻¹ at hcurv
 rw[hsplit,← hS_card] at hcurv
 rw[hsub_cast] at hrest
 have hlt : (S.card : ℚ) < 4 := by linarith
 have hnat : S.card < 4 := by exact_mod_cast hlt
 omega
theorem v4 {n : ℕ} {G : SimpleGraph (Fin n)} (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (d : G.Dart) (hsize : _fz rot d <= 6 \/ 12 <= _fz rot d) :
  ∀ i j : ℕ,i < j -> j < _fz rot d ->
   ((_fs rot)^[i] d).fst ≠ ((_fs rot)^[j] d).fst := by
 set f := _fs rot
 set N := _fz rot d
 have hper : Function.minimalPeriod f d = N := (we rot d).symm
 suffices hred : ∀ e : G.Dart,_fz rot e = N ->
   ∀ k : ℕ,0 < k -> 2 * k <= N -> (f^[k] e).fst ≠ e.fst by
  intro i j hij hj heq
  have hd_sz : ∀ t : ℕ,_fz rot (f^[t] d) = N := fun t => wg rot d t
  by_cases hhalf : 2 * (j - i) <= N
  .
   apply hred (f^[i] d) (hd_sz i) (j - i) (by omega) hhalf
   rw[← Function.iterate_add_apply,show j - i + i = j by omega]
   exact heq.symm
  .
   apply hred (f^[j] d) (hd_sz j) (N - (j - i)) (by omega) (by omega)
   rw[← Function.iterate_add_apply,show N - (j - i) + j = i + N by omega,
    Function.iterate_add_apply,← hper,Function.iterate_minimalPeriod]
   exact heq
 intro e heN k hk h2k hfst
 have hper_e : Function.minimalPeriod f e = N := by rw[← we,heN]
 have hk_lt : k < N := by omega
 have hne_dart : f^[k] e ≠ e := by
  intro heq
  have h0 := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := e)
   (by show k < Function.minimalPeriod f e;rw[hper_e];exact hk_lt)
   (by show 0 < Function.minimalPeriod f e;rw[hper_e];omega)
   heq
  omega
 have hsz_fk : _fz rot (f^[k] e) = N := by
  rw[wg,heN]
 rcases hsize with hN6 | hN12
 ·
  have hk3 : k <= 3 := by omega
  interval_cases k
  ·
   simp only[Function.iterate_one] at hfst
   rw[qS rot q1] at hfst
   exact G.ne_of_adj e.adj hfst.symm
  ·
   simp only[Function.iterate_succ_apply'] at hfst
   rw[qS rot q1] at hfst
   have hfe_fst : (f e).fst = e.snd := qS rot q1 e
   have hfe_eq : f e = e.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hfe_fst hfst)
   have hrot_fix : rot e.symm = e.symm := hfe_eq
   have hper1 : Function.minimalPeriod rot e.symm = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hrot_fix
   rw[wh rot q1] at hper1
   have h3 := q7 e.symm.fst
   omega
  ·
   have hN_eq6 : N = 6 := by omega
   have hdeg_e : Nat.card (G.neighborSet e.fst) = 3 :=
    jM rot q7 qA qv hne_dart.symm hfst.symm (by omega) (by omega)
   have hrot_per : Function.minimalPeriod rot e = 3 := by
    rw[wh rot q1,hdeg_e]
   have hsc_rot : rot.SameCycle e (f^[3] e) := (q1 e (f^[3] e)).mpr hfst.symm
   obtain ⟨m,hm⟩ := hsc_rot
   have hrot3 : rot^[3] e = e := by rw[← hrot_per];exact Function.iterate_minimalPeriod
   have hmem : f^[3] e = rot e \/ f^[3] e = rot (rot e) := by
    have h_orb : ∀ t : ℤ,(rot ^ t) e = e \/ (rot ^ t) e = rot e \/ (rot ^ t) e = rot (rot e) := by
     intro t
     have hper3 : (rot ^ (3 : ℤ)) e = e := by
      change (rot ^ (3 : ℕ)) e = e
      rw[Equiv.Perm.coe_pow]
      exact hrot3
     have hmod3 : t % 3 = 0 \/ t % 3 = 1 \/ t % 3 = 2 := by omega
     have hdiv : t = t % 3 + 3 * (t / 3) := by omega
     have hmul3 : ∀ q : ℤ,(rot ^ (3 * q)) e = e := by
      intro q
      rw[zpow_mul]
      induction q using Int.induction_on with
      | zero => simp
      | succ a ih => rw[zpow_add,zpow_one,Equiv.Perm.mul_apply,hper3,ih]
      | pred a ih =>
       rw[zpow_sub,zpow_one,Equiv.Perm.mul_apply]
       have hinv : ((rot ^ (3 : ℤ))⁻¹ : Equiv.Perm G.Dart) e = e := by
        have := congrArg (⇑((rot ^ (3 : ℤ))⁻¹ : Equiv.Perm G.Dart)) hper3
        simpa using this.symm
       rw[hinv,ih]
     have ht : (rot ^ t) e = (rot ^ (t % 3)) e := by
      conv_lhs => rw[hdiv,zpow_add,Equiv.Perm.mul_apply,hmul3]
     rw[ht]
     rcases hmod3 with h0 | h1 | h2
     . left;rw[h0];simp
     . right;left;rw[h1];simp
     . right;right;rw[h2];change (rot ^ (2 : ℕ)) e = rot (rot e);rw[Equiv.Perm.coe_pow];rfl
    rcases h_orb m with h0 | h1 | h2
    . exact (hne_dart (hm.symm.trans h0)).elim
    . left;exact hm.symm.trans h1
    . right;exact hm.symm.trans h2
   rcases hmem with h1 | h2
   ·
    have hfe : f (f^[2] e) = f e.symm := by
     calc
      f (f^[2] e) = f^[3] e := rfl
      _ = rot e := h1
      _ = f e.symm := by simp [f,wC]
    have h2e : f^[2] e = e.symm := f.injective hfe
    have hbad : (f e).snd = (f e).fst := by
     have h1' : (f (f e)).fst = (f e).snd := qS rot q1 (f e)
     have h2' : f (f e) = e.symm := h2e
     rw[h2'] at h1'
     have h3' : (f e).fst = e.snd := qS rot q1 e
     exact h1'.symm.trans h3'.symm
    exact G.ne_of_adj (f e).adj hbad.symm
   ·
    have hfe : f (f^[3] e).symm = f (f^[5] e) := by
     have hL : f (f^[3] e).symm = rot (f^[3] e) := by simp [f,wC]
     have hR : f (f^[5] e) = e := by
      change f^[6] e = e
      rw[← hN_eq6,← hper_e]
      exact Function.iterate_minimalPeriod
     rw[hL,h2,hR]
     exact hrot3
    have h5e : (f^[3] e).symm = f^[5] e := f.injective hfe
    have hbad : (f^[4] e).snd = (f^[4] e).fst := by
     have h1' : (f (f^[4] e)).fst = (f^[4] e).snd := qS rot q1 (f^[4] e)
     have h2' : f (f^[4] e) = (f^[3] e).symm := h5e.symm
     rw[h2'] at h1'
     have h3' : (f^[4] e).fst = (f^[3] e).snd := qS rot q1 (f^[3] e)
     exact h1'.symm.trans h3'.symm
    exact G.ne_of_adj (f^[4] e).adj hbad.symm
 . exact ye rot q7 qA qv hne_dart hfst (by omega) (by omega)
end AdmissibleArithmetic
section OrbitAndBigClose
variable {n : ℕ} {G : SimpleGraph (Fin n)}
lemma qs {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ.symm x) = x := σ.apply_symm_apply x
lemma qD {α : Type*} (σ : Equiv.Perm α) (x : α) : σ.symm (σ x) = x := σ.symm_apply_apply x
lemma qs' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
lemma qD' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
lemma qq (rot : _P G) (d : G.Dart) :
  (_fs rot)^[_fz rot d] d = d := by
 rw[we rot d]
 exact Function.iterate_minimalPeriod
lemma zx (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  rot^[Nat.card (G.neighborSet d.fst)] d = d := by
 rw[← wh rot q1 d]
 exact Function.iterate_minimalPeriod
lemma zI (rot : _P G)
  (q1 : _HR rot) (d : G.Dart)
  {i j : ℕ} (hi : i < Nat.card (G.neighborSet d.fst))
  (hj : j < Nat.card (G.neighborSet d.fst))
  (h : rot^[i] d = rot^[j] d) : i = j := by
 have hp := wh rot q1 d
 exact Function.iterate_injOn_Iio_minimalPeriod (by show i < _;rw[hp];exact hi)
  (by show j < _;rw[hp];exact hj) h
lemma j8 (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  (by
   classical exact Finset.univ.filter (fun x : G.Dart => x.fst = d.fst)) =
   (Finset.range (Nat.card (G.neighborSet d.fst))).image (fun i => rot^[i] d) := by
 classical
 set m := Nat.card (G.neighborSet d.fst)
 have hsub : (Finset.range m).image (fun i => rot^[i] d) ⊆
   Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) := by
  intro x hx
  rcases _mI.mp hx with ⟨i,_,rfl⟩
  simp [w6 rot q1]
 have hcard : ((Finset.range m).image (fun i => rot^[i] d)).card =
   (Finset.univ.filter (fun x : G.Dart => x.fst = d.fst)).card := by
  rw[Finset.card_image_of_injOn,Finset.card_range,zs]
  intro i hi j hj hij
  exact zI rot q1 d (_mR.mp hi) (_mR.mp hj) hij
 exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
lemma y2 (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) (g : G.Dart -> ℚ) :
  (by
   classical exact ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst),g x) =
   ∑ i ∈ Finset.range (Nat.card (G.neighborSet d.fst)),g (rot^[i] d) := by
 classical
 rw[j8 rot q1 d,Finset.sum_image]
 intro i hi j hj hij
 exact zI rot q1 d (_mR.mp hi) (_mR.mp hj) hij
lemma wH (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  curvature rot d.fst =
   1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
   ∑ i ∈ Finset.range (Nat.card (G.neighborSet d.fst)),(_fz rot (rot^[i] d) : ℚ)⁻¹ := by
 classical
 simp only[curvature]
 congr 1
 exact y2 rot q1 d (fun x => (_fz rot x : ℚ)⁻¹)
lemma zR (rot : _P G)
  (q1 : _HR rot)
  {d e : G.Dart} (hfst : e.fst = d.fst) :
  ∃ i < Nat.card (G.neighborSet d.fst),rot^[i] d = e := by
 classical
 have hmem : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) := by simp [hfst]
 rw[j8 rot q1 d,_mI] at hmem
 rcases hmem with ⟨i,hi,he⟩
 exact ⟨i,_mR.mp hi,he⟩
lemma yR (rot : _P G)
  (q1 : _HR rot) (d : G.Dart)
  (qv : 0 < Nat.card (G.neighborSet d.fst)) :
  rot⁻¹ d = rot^[Nat.card (G.neighborSet d.fst) - 1] d := by
 apply rot.injective
 rw[qs',← Function.iterate_succ_apply' (f := rot),
  show (Nat.card (G.neighborSet d.fst) - 1).succ = Nat.card (G.neighborSet d.fst) by omega]
 exact (zx rot q1 d).symm
lemma v8 (rot : _P G)
  (q1 : _HR rot) (d : G.Dart)
  (h3 : Nat.card (G.neighborSet d.fst) = 3) :
  curvature rot d.fst =
   (_fz rot d : ℚ)⁻¹ + (_fz rot (rot d) : ℚ)⁻¹ +
    (_fz rot (rot (rot d)) : ℚ)⁻¹ - 1 / 2 := by
 rw[wH rot q1 d,h3]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
  Function.iterate_zero,Function.iterate_succ_apply',id_eq]
 push_cast
 ring
lemma v9 (rot : _P G)
  (q1 : _HR rot) (d : G.Dart)
  (h4 : Nat.card (G.neighborSet d.fst) = 4) :
  curvature rot d.fst =
   (_fz rot d : ℚ)⁻¹ + (_fz rot (rot d) : ℚ)⁻¹ +
    (_fz rot (rot (rot d)) : ℚ)⁻¹ + (_fz rot (rot (rot (rot d))) : ℚ)⁻¹ - 1 := by
 rw[wH rot q1 d,h4]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
  Function.iterate_zero,Function.iterate_succ_apply',id_eq]
 push_cast
 ring
lemma va (rot : _P G)
  (q1 : _HR rot) (d : G.Dart)
  (h5 : Nat.card (G.neighborSet d.fst) = 5) :
  curvature rot d.fst =
   (_fz rot d : ℚ)⁻¹ + (_fz rot (rot d) : ℚ)⁻¹ +
    (_fz rot (rot (rot d)) : ℚ)⁻¹ + (_fz rot (rot (rot (rot d))) : ℚ)⁻¹ +
    (_fz rot (rot (rot (rot (rot d)))) : ℚ)⁻¹ - 3 / 2 := by
 rw[wH rot q1 d,h5]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
  Function.iterate_zero,Function.iterate_succ_apply',id_eq]
 push_cast
 ring
end OrbitAndBigClose
section DischargingStep4
section PureComputable
def zV : List ℕ -> ℤ
 | [a,b,c] => 2 * ((b : ℤ) * c + a * c + a * b) - (a : ℤ) * b * c
 | [a,b,c,d] =>
   (b : ℤ) * c * d + a * c * d + a * b * d + a * b * c - (a : ℤ) * b * c * d
 | [a,b,c,d,e] =>
   2 * ((b : ℤ) * c * d * e + a * c * d * e + a * b * d * e + a * b * c * e + a * b * c * d) -
    3 * (a : ℤ) * b * c * d * e
 | _ => 0
def zt : List ℕ -> ℤ
 | [a,b,c] => 2 * (a : ℤ) * b * c
 | [a,b,c,d] => (a : ℤ) * b * c * d
 | [a,b,c,d,e] => 2 * (a : ℤ) * b * c * d * e
 | _ => 1
def zY (L : List ℕ) : ℚ :=
 1 - (L.length : ℚ) / 2 + (L.map (fun k : ℕ => (k : ℚ)⁻¹)).sum
lemma wI (L : List ℕ) (hlen : L.length = 3 \/ L.length = 4 \/ L.length = 5)
  (qv : ∀ k ∈ L,0 < k) :
  zY L = (zV L : ℚ) / (zt L : ℚ) := by
 rcases hlen with h3 | h4 | h5
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | _⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h3 <;> try omega
  have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv a (by simp)).ne'
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv b (by simp)).ne'
  have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv c (by simp)).ne'
  simp only[zY,zV,zt,List.length_cons,List.length_nil,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  push_cast;field_simp;ring
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | _⟩⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h4 <;> try omega
  have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv a (by simp)).ne'
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv b (by simp)).ne'
  have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv c (by simp)).ne'
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv d (by simp)).ne'
  simp only[zY,zV,zt,List.length_cons,List.length_nil,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  push_cast;field_simp;ring
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | _⟩⟩⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h5 <;> try omega
  have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv a (by simp)).ne'
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv b (by simp)).ne'
  have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv c (by simp)).ne'
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv d (by simp)).ne'
  have he : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qv e (by simp)).ne'
  simp only[zY,zV,zt,List.length_cons,List.length_nil,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  push_cast;field_simp;ring
lemma jq (L : List ℕ) (hlen : L.length = 3 \/ L.length = 4 \/ L.length = 5)
  (qv : ∀ k ∈ L,0 < k) : (0 : ℤ) < zt L := by
 rcases hlen with h3 | h4 | h5
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | _⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h3 <;> try omega
  have ha : (0 : ℤ) < a := Nat.cast_pos.mpr (qv a (by simp))
  have hb : (0 : ℤ) < b := Nat.cast_pos.mpr (qv b (by simp))
  have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (qv c (by simp))
  simp only[zt];positivity
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | _⟩⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h4 <;> try omega
  have ha : (0 : ℤ) < a := Nat.cast_pos.mpr (qv a (by simp))
  have hb : (0 : ℤ) < b := Nat.cast_pos.mpr (qv b (by simp))
  have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (qv c (by simp))
  have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (qv d (by simp))
  simp only[zt];positivity
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | _⟩⟩⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h5 <;> try omega
  have ha : (0 : ℤ) < a := Nat.cast_pos.mpr (qv a (by simp))
  have hb : (0 : ℤ) < b := Nat.cast_pos.mpr (qv b (by simp))
  have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (qv c (by simp))
  have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (qv d (by simp))
  have he : (0 : ℤ) < e := Nat.cast_pos.mpr (qv e (by simp))
  simp only[zt];positivity
def qp (L : List ℕ) (wNum wDen bNum bDen : ℤ) : Bool :=
 decide (bNum * wDen * 209 * zt L <= wNum * (209 * zV L - 2 * zt L) * bDen)
lemma yJ (L : List ℕ) (hlen : L.length = 3 \/ L.length = 4 \/ L.length = 5)
  (qv : ∀ k ∈ L,0 < k) {wNum wDen bNum bDen : ℤ}
  (hwDen : 0 < wDen) (hbDen : 0 < bDen)
  (h : qp L wNum wDen bNum bDen = true) :
  (bNum : ℚ) / (bDen : ℚ) <= ((wNum : ℚ) / (wDen : ℚ)) * (zY L - 2 / 209) := by
 have hden : (0 : ℤ) < zt L := jq L hlen qv
 have hdenQ : (0 : ℚ) < (zt L : ℚ) := by exact_mod_cast hden
 have hwQ : (0 : ℚ) < (wDen : ℚ) := by exact_mod_cast hwDen
 have hbQ : (0 : ℚ) < (bDen : ℚ) := by exact_mod_cast hbDen
 have hint : bNum * wDen * 209 * zt L <= wNum * (209 * zV L - 2 * zt L) * bDen :=
  of_decide_eq_true h
 have hq : (bNum : ℚ) * wDen * 209 * zt L <=
   (wNum : ℚ) * (209 * zV L - 2 * zt L) * bDen := by exact_mod_cast hint
 rw[wI L hlen qv]
 rw[div_le_iff₀ hbQ]
 have hrew : ((wNum : ℚ) / wDen) * ((zV L : ℚ) / zt L - 2 / 209) * bDen =
   ((wNum : ℚ) * (209 * zV L - 2 * zt L) * bDen) / (wDen * 209 * zt L) := by
  field_simp
 rw[hrew,le_div_iff₀ (by positivity : (0 : ℚ) < wDen * 209 * zt L)]
 linarith
def yT : List (List ℕ) := (List.range' 3 39).map (fun c => [3,3,c])
def yU : List (List ℕ) := (List.range' 4 38).map (fun c => [3,4,c])
def yV : List (List ℕ) := (List.range' 5 37).map (fun c => [3,5,c])
def yW : List (List ℕ) := (List.range' 6 36).map (fun c => [3,6,c])
def yX : List (List ℕ) := (List.range' 7 35).map (fun c => [3,7,c])
def yY : List (List ℕ) := (List.range' 8 16).map (fun c => [3,8,c])
def yZ : List (List ℕ) := (List.range' 9 9).map (fun c => [3,9,c])
def yO : List (List ℕ) := (List.range' 10 5).map (fun c => [3,10,c])
def yq : List (List ℕ) := [[3,11,11],[3,11,12],[3,11,13]]
def v0 : List (List ℕ) := (List.range' 4 38).map (fun c => [4,4,c])
def v1 : List (List ℕ) := (List.range' 5 15).map (fun c => [4,5,c])
def wM : List (List ℕ) :=
 [[4,6,6],[4,6,7],[4,6,8],[4,6,9],[4,6,10],[4,6,11],
  [4,7,7],[4,7,8],[4,7,9],
  [5,5,5],[5,5,6],[5,5,7],[5,5,8],[5,5,9],
  [5,6,6],[5,6,7]]
def yH : List (List ℕ) := (List.range' 3 39).map (fun d => [3,3,3,d])
def jy : List (List ℕ) :=
 (List.range' 4 8).map (fun d => [3,3,4,d]) ++
 [[3,3,5,5],[3,3,5,6],[3,3,5,7],[3,4,4,4],[3,4,4,5]]
def yP : List (List ℕ) := [[3,3,3,3,3],[3,3,3,3,4],[3,3,3,3,5]]
def qV : List (List (List ℕ)) :=
 [yT,yU,yV,yW,yX,yY,yZ,yO,yq,
  v0,v1,wM,yH,jy,yP]
def qr : List (List ℕ) := qV.flatten
def zJ (p : List ℕ -> Bool) : Bool :=
 qV.all (fun ch => ch.all p)
lemma qE {p : List ℕ -> Bool} (h : zJ p = true) {L : List ℕ}
  (hL : L ∈ qr) : p L = true := by
 unfold qr at hL
 rw[List.mem_flatten] at hL
 obtain ⟨ch,hch,hLch⟩ := hL
 unfold zJ at h
 rw[List.all_eq_true] at h
 have hch' := h ch hch
 rw[List.all_eq_true] at hch'
 exact hch' L hLch
lemma v5 : (qV.map List.length).sum = 342 := by decide
lemma wq :
  zJ (fun L =>
   decide (L.length = 3 \/ L.length = 4 \/ L.length = 5) &&
   L.all (fun k => decide (3 <= k /\ k <= 41)) &&
   decide (0 < zV L)) = true := by decide
lemma qJ {ch : List (List ℕ)} {L : List ℕ}
  (hch : ch ∈ qV) (hL : L ∈ ch) : L ∈ qr :=
 List.mem_flatten.mpr ⟨ch,hch,hL⟩
lemma mem_map_range' {f : ℕ -> List ℕ} {s len x : ℕ}
  (h1 : s <= x) (h2 : x < s + len) : f x ∈ (List.range' s len).map f := by
 rw[List.mem_map]
 refine ⟨x,?_,rfl⟩
 rw[List.mem_range']
 exact ⟨x - s,by omega,by omega⟩
lemma qK {a b : ℕ} (hb : 0 < b) (h : b <= a) : (a : ℚ)⁻¹ <= (b : ℚ)⁻¹ :=
 inv_anti₀ (by exact_mod_cast hb) (by exact_mod_cast h)
lemma jt (L : List ℕ)
  (hlen : L.length = 3 \/ L.length = 4 \/ L.length = 5)
  (hsort : L.Pairwise (· <= ·))
  (hbound : ∀ k ∈ L,3 <= k /\ k <= 41)
  (qv : 0 < zY L) : L ∈ qr := by
 have hpos_k : ∀ k ∈ L,0 < k := fun k hk => by have := (hbound k hk).1;omega
 have hnum_pos : (0 : ℤ) < zV L := by
  have heq := wI L hlen hpos_k
  have hden : (0 : ℚ) < (zt L : ℚ) := by exact_mod_cast jq L hlen hpos_k
  rw[heq,div_pos_iff_of_pos_right hden] at qv
  exact_mod_cast qv
 rcases hlen with h3 | h4 | h5
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | _⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h3 <;> try omega
  simp only[List.pairwise_cons,_lC,_lN,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hsort
  obtain ⟨⟨hab,_⟩,⟨hbc,_⟩⟩ := hsort
  obtain ⟨ha1,ha2⟩ := hbound a (by simp)
  obtain ⟨hb1,hb2⟩ := hbound b (by simp)
  obtain ⟨hc1,hc2⟩ := hbound c (by simp)
  simp only[zY,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero] at qv
  simp only[zV] at hnum_pos
  have ha5 : a <= 5 := by
   by_contra h
   have h1 := qK (by omega : 0 < 6) (by omega : 6 <= a)
   have h2 := qK (by omega : 0 < 6) (by omega : 6 <= b)
   have h3' := qK (by omega : 0 < 6) (by omega : 6 <= c)
   push_cast at qv;linarith
  have hb11 : b <= 11 := by
   by_contra h
   have h1 := qK (by omega : 0 < 3) ha1
   have h2 := qK (by omega : 0 < 12) (by omega : 12 <= b)
   have h3' := qK (by omega : 0 < 12) (by omega : 12 <= c)
   push_cast at qv;linarith
  interval_cases a
  .
   interval_cases b
   . exact qJ (ch := yT) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   . exact qJ (ch := yU) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   . exact qJ (ch := yV) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   . exact qJ (ch := yW) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   . exact qJ (ch := yX) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hc23 : c <= 23 := by omega
    exact qJ (ch := yY) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hc17 : c <= 17 := by omega
    exact qJ (ch := yZ) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hc14 : c <= 14 := by omega
    exact qJ (ch := yO) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hc13 : c <= 13 := by omega
    apply qJ (ch := yq) (by simp [qV])
    interval_cases c <;> simp [yq]
  .
   have hb7 : b <= 7 := by
    by_contra h
    have h2 := qK (by omega : 0 < 8) (by omega : 8 <= b)
    have h3' := qK (by omega : 0 < 8) (by omega : 8 <= c)
    push_cast at qv;linarith
   interval_cases b
   . exact qJ (ch := v0) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hc19 : c <= 19 := by omega
    exact qJ (ch := v1) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hc11 : c <= 11 := by omega
    apply qJ (ch := wM) (by simp [qV])
    interval_cases c <;> simp [wM]
   .
    have hc9 : c <= 9 := by omega
    apply qJ (ch := wM) (by simp [qV])
    interval_cases c <;> simp [wM]
  .
   have hb6 : b <= 6 := by
    by_contra h
    have h2 := qK (by omega : 0 < 7) (by omega : 7 <= b)
    have h3' := qK (by omega : 0 < 7) (by omega : 7 <= c)
    push_cast at qv;linarith
   interval_cases b
   .
    have hc9 : c <= 9 := by omega
    apply qJ (ch := wM) (by simp [qV])
    interval_cases c <;> simp [wM]
   .
    have hc7 : c <= 7 := by omega
    apply qJ (ch := wM) (by simp [qV])
    interval_cases c <;> simp [wM]
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | _⟩⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h4 <;> try omega
  simp only[List.pairwise_cons,_lC,_lN,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hsort
  obtain ⟨⟨hab,_,_⟩,⟨hbc,_⟩,⟨hcd,_⟩⟩ := hsort
  obtain ⟨ha1,ha2⟩ := hbound a (by simp)
  obtain ⟨hb1,hb2⟩ := hbound b (by simp)
  obtain ⟨hc1,hc2⟩ := hbound c (by simp)
  obtain ⟨hd1,hd2⟩ := hbound d (by simp)
  simp only[zY,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero] at qv
  simp only[zV] at hnum_pos
  have ha3 : a = 3 := by
   by_contra h
   have h1 := qK (by omega : 0 < 4) (by omega : 4 <= a)
   have h2 := qK (by omega : 0 < 4) (by omega : 4 <= b)
   have h3' := qK (by omega : 0 < 4) (by omega : 4 <= c)
   have h4' := qK (by omega : 0 < 4) (by omega : 4 <= d)
   push_cast at qv;linarith
  subst ha3
  have hb4 : b <= 4 := by
   by_contra h
   have h2 := qK (by omega : 0 < 5) (by omega : 5 <= b)
   have h3' := qK (by omega : 0 < 5) (by omega : 5 <= c)
   have h4' := qK (by omega : 0 < 5) (by omega : 5 <= d)
   push_cast at qv;linarith
  have hc5 : c <= 5 := by
   by_contra h
   have h2 := qK (by omega : 0 < 3) hb1
   have h3' := qK (by omega : 0 < 6) (by omega : 6 <= c)
   have h4' := qK (by omega : 0 < 6) (by omega : 6 <= d)
   push_cast at qv;linarith
  interval_cases b
  .
   interval_cases c
   . exact qJ (ch := yH) (by simp [qV]) (mem_map_range' (by omega) (by omega))
   .
    have hd11 : d <= 11 := by omega
    apply qJ (ch := jy) (by simp [qV])
    exact List.mem_append_left _ (mem_map_range' (by omega) (by omega))
   .
    have hd7 : d <= 7 := by omega
    apply qJ (ch := jy) (by simp [qV])
    apply List.mem_append_right
    interval_cases d <;> simp
  .
   have hc4 : c = 4 := by
    by_contra h
    have h3' := qK (by omega : 0 < 5) (by omega : 5 <= c)
    have h4' := qK (by omega : 0 < 5) (by omega : 5 <= d)
    push_cast at qv;linarith
   subst hc4
   have hd5 : d <= 5 := by omega
   apply qJ (ch := jy) (by simp [qV])
   apply List.mem_append_right
   interval_cases d <;> simp
 .
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | _⟩⟩⟩⟩⟩ <;> simp only[List.length_cons,List.length_nil] at h5 <;> try omega
  simp only[List.pairwise_cons,_lC,_lN,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hsort
  obtain ⟨⟨hab,_,_,_⟩,⟨hbc,_,_⟩,⟨hcd,_⟩,⟨hde,_⟩⟩ := hsort
  obtain ⟨ha1,ha2⟩ := hbound a (by simp)
  obtain ⟨hb1,hb2⟩ := hbound b (by simp)
  obtain ⟨hc1,hc2⟩ := hbound c (by simp)
  obtain ⟨hd1,hd2⟩ := hbound d (by simp)
  obtain ⟨he1,he2⟩ := hbound e (by simp)
  simp only[zY,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero] at qv
  simp only[zV] at hnum_pos
  have hd3 : d = 3 := by
   by_contra h
   have h1 := qK (by omega : 0 < 3) ha1
   have h2 := qK (by omega : 0 < 3) hb1
   have h3' := qK (by omega : 0 < 3) hc1
   have h4' := qK (by omega : 0 < 4) (by omega : 4 <= d)
   have h5' := qK (by omega : 0 < 4) (by omega : 4 <= e)
   push_cast at qv;linarith
  have ha3 : a = 3 := by omega
  have hb3 : b = 3 := by omega
  have hc3 : c = 3 := by omega
  subst ha3 hb3 hc3 hd3
  have he5 : e <= 5 := by omega
  apply qJ (ch := yP) (by simp [qV])
  interval_cases e <;> simp [yP]
def qT (L : List ℕ) : Bool :=
 L == [5,6,7] || L == [3,3,5,7]
def qL (L : List ℕ) : Bool :=
 L.all (fun k => k == 3 || k == 4)
def zb (L : List ℕ) : Bool :=
 match L with
 | [4,5,a] => decide (14 <= a /\ a <= 19)
 | _ => false
def zp (L : List ℕ) : Bool :=
 L == [3,4,5] || L == [3,3,4,5] || L == [3,4,4,5]
def qN (L : List ℕ) (isBeta qf : Bool) (k : ℕ) : ℕ :=
 match L with
 | [5,6,7] | [3,3,5,7] => 0
 | [3,3,a] =>
   if a = 11 then (if k = 11 then 42 else 0)
   else if 13 <= a /\ a <= 41 /\ a ≠ 19 then (if k = a then 84 else 0)
   else 0
 | [3,4,a] =>
   if 5 <= a /\ a <= 41 /\ a ≠ 6 /\ a ≠ 8 /\ a ≠ 9 /\ a ≠ 10 /\ a ≠ 12 then
    (if k = a then 42 else 0)
   else 0
 | [3,5,a] =>
   if a = 11 then (if k = 11 then 42 else 0)
   else if 14 <= a /\ a <= 19 then (if k = 5 \/ k = a then 42 else 0)
   else if 20 <= a /\ a <= 39 then (if k = a then 42 else 0)
   else if a = 40 \/ a = 41 then (if k = a then 84 else 0)
   else 0
 | [3,6,a] =>
   if a = 11 then (if k = 11 then 84 else 0)
   else if 14 <= a /\ a <= 41 /\ a ≠ 19 then (if k = a then 84 else 0)
   else 0
 | [3,7,a] =>
   if a = 8 \/ a = 9 then (if k = 7 then 42 else 0)
   else if a = 11 then (if k = 11 then 84 else 0)
   else if 14 <= a /\ a <= 41 /\ a ≠ 19 then (if k = a then 84 else 0)
   else 0
 | [3,8,a] =>
   if a = 11 then (if k = 11 then 84 else 0)
   else if 14 <= a /\ a <= 23 /\ a ≠ 19 then (if k = a then 84 else 0)
   else 0
 | [3,9,a] =>
   if a = 11 then (if k = 11 then 84 else 0)
   else if 14 <= a /\ a <= 17 then (if k = a then 84 else 0)
   else 0
 | [3,10,a] =>
   if a = 11 then (if k = 11 then 84 else 0)
   else if a = 14 then (if k = 14 then 84 else 0)
   else 0
 | [3,11,11] => if k = 11 then 42 else 0
 | [3,11,12] => if k = 11 then 84 else 0
 | [3,11,13] =>
   if isBeta then (if k = 11 then 36 else if k = 13 then 48 else 0)
   else (if k = 11 then 12 else if k = 13 then 72 else 0)
 | [4,4,a] =>
   if a = 5 \/ a = 7 \/ a = 11 \/ a = 13 \/ a = 19 then (if k = a then 84 else 0) else 0
 | [4,5,5] => if k = 5 then 42 else 0
 | [4,5,6] => if k = 5 then 42 else 0
 | [4,5,7] => if k = 5 \/ k = 7 then 42 else 0
 | [4,5,11] => if k = 5 \/ k = 11 then 42 else 0
 | [4,5,19] => if k = 5 then 63 else if k = 19 then 21 else 0
 | [4,5,a] => if 8 <= a /\ a <= 18 /\ a ≠ 11 then (if k = 5 then 84 else 0) else 0
 | [4,6,7] => if k = 7 then 84 else 0
 | [4,6,11] => if k = 11 then 84 else 0
 | [4,7,7] => if k = 7 then 42 else 0
 | [4,7,a] => if a = 8 \/ a = 9 then (if k = 7 then 84 else 0) else 0
 | [3,3,3,a] =>
   if a = 11 then (if k = 11 then 28 else 0)
   else if 13 <= a /\ a <= 41 /\ a ≠ 19 then (if k = a then 84 else 0)
   else 0
 | [3,3,4,5] => if k = 5 then 42 else 0
 | [3,3,4,7] => if k = 7 then 21 else 0
 | [3,3,4,11] => if k = 11 then 84 else 0
 | [3,4,4,5] => if qf then 0 else (if k = 5 then 84 else 0)
 | _ => 0
def j4 (L : List ℕ) : ℕ :=
 if qT L then 84 else 0
def zr (L : List ℕ) : ℕ :=
 match L with
 | [3,3,a] => if 5 <= a /\ a <= 10 then 84 else if a = 19 then 84 else 0
 | [3,5,a] =>
   if 5 <= a /\ a <= 10 then 84
   else if a = 11 then 42
   else if a = 12 \/ a = 13 then 84
   else if 20 <= a /\ a <= 39 then 42
   else 0
 | [3,6,a] => if (6 <= a /\ a <= 10 /\ a ≠ 7) \/ a = 12 \/ a = 13 \/ a = 19 then 84 else 0
 | [3,7,a] => if a = 12 \/ a = 13 \/ a = 19 then 84 else 0
 | [3,8,a] => if a = 12 \/ a = 13 \/ a = 19 then 84 else 0
 | [3,9,a] => if a = 12 \/ a = 13 then 84 else 0
 | [3,10,a] => if a = 12 \/ a = 13 then 84 else 0
 | [4,4,a] => if 6 <= a /\ a <= 41 /\ a ≠ 7 /\ a ≠ 11 /\ a ≠ 13 /\ a ≠ 19 then 84 else 0
 | [4,6,a] => if a = 6 \/ a = 8 \/ a = 9 \/ a = 10 then 84 else 0
 | [5,5,a] => if 5 <= a /\ a <= 9 then 84 else 0
 | [5,6,6] => 84
 | [3,3,3,19] => 84
 | [3,3,4,a] => if 8 <= a /\ a <= 10 then 84 else 0
 | [3,3,5,5] | [3,3,5,6] => 84
 | _ => 0
def z7 (L : List ℕ) (qf : Bool) : ℕ :=
 if qL L then 84
 else match L with
 | [3,3,11] => 42
 | [3,3,12] => 84
 | [3,4,a] =>
   if a = 6 \/ a = 8 \/ a = 9 \/ a = 10 \/ a = 12 then 84
   else if 5 <= a /\ a <= 41 then 42
   else 0
 | [3,6,7] => 84
 | [3,7,7] | [3,7,10] => 84
 | [3,7,8] | [3,7,9] => 42
 | [3,a,b] => if 8 <= a /\ a <= b /\ b <= 10 then 84 else 0
 | [4,5,6] => 42
 | [3,3,3,11] => 56
 | [3,3,3,a] => if 5 <= a /\ a <= 12 then 84 else 0
 | [3,3,4,5] => 42
 | [3,3,4,6] => 84
 | [3,3,4,7] => 63
 | [3,4,4,5] => if qf then 84 else 0
 | [3,3,3,3,5] => 84
 | _ => 0
def qY (L : List ℕ) (qf : Bool) : ℕ :=
 if qL L then 28
 else match L with
 | [3,3,11] => 42
 | [3,3,12] => 84
 | [3,4,a] =>
   if a = 8 \/ a = 9 \/ a = 10 \/ a = 12 then 84
   else if 5 <= a /\ a <= 41 then 42
   else 0
 | [3,6,7] => 84
 | [3,7,7] | [3,7,10] => 84
 | [3,7,8] | [3,7,9] => 42
 | [3,a,b] => if 8 <= a /\ a <= b /\ b <= 10 then 84 else 0
 | [4,5,6] => 42
 | [3,3,3,11] => 28
 | [3,3,3,12] => 42
 | [3,3,3,a] => if 5 <= a /\ a <= 10 then 84 else 0
 | [3,3,4,5] => 42
 | [3,3,4,6] => 42
 | [3,3,4,7] => 63
 | [3,4,4,5] => if qf then 84 else 0
 | [3,3,3,3,5] => 84
 | _ => 0
lemma y3 :
  zJ (fun L =>
   [false,true].all fun b =>
    [false,true].all fun s =>
     ((L.map (qN L b s)).sum + j4 L + zr L + z7 L s == 84)) = true := by
 decide
def zk (L : List ℕ) (isBeta qf : Bool) (k : ℕ) : ℚ :=
 (qN L isBeta qf k : ℚ) / 84
def wO (L : List ℕ) : ℚ := (j4 L : ℚ) / 84
def wi (L : List ℕ) : ℚ := (zr L : ℚ) / 84
def z6 (L : List ℕ) (qf : Bool) : ℚ := (z7 L qf : ℚ) / 84
def qW (L : List ℕ) (qf : Bool) : ℚ := (qY L qf : ℚ) / 84
lemma yr (L : List ℕ) (f : ℕ -> ℕ) (c : ℚ) :
  (L.map (fun k => (f k : ℚ) / c)).sum = ((L.map f).sum : ℚ) / c := by
 induction L with
 | nil => simp
 | cons x xs ih =>
  simp only[List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]
lemma jN {L : List ℕ} (hL : L ∈ qr) (b s : Bool) :
  (L.map (zk L b s)).sum + wO L + wi L + z6 L s = 1 := by
 have h := qE y3 hL
 simp only[List.all_cons,List.all_nil,Bool.and_true,_bA,_bE] at h
 have h84 : (L.map (qN L b s)).sum + j4 L + zr L + z7 L s = 84 := by
  cases b <;> cases s <;> simp_all
 have hmap : (L.map (zk L b s)).sum = ((L.map (qN L b s)).sum : ℚ) / 84 :=
  yr L (qN L b s) 84
 rw[hmap,wO,wi,z6]
 have h84Q : ((L.map (qN L b s)).sum : ℚ) + (j4 L : ℚ) +
   (zr L : ℚ) + (z7 L s : ℚ) = 84 := by exact_mod_cast h84
 linarith
lemma jr :
  zJ (fun L => !qL L || decide ((L.map (fun s => if s == 4 then 2 else 1)).sum <= 7)) = true := by
 decide
lemma jE :
  zJ (fun L => [false,true].all fun s => decide (qY L s <= z7 L s)) = true := by
 decide
lemma wy {L : List ℕ} (hL : L ∈ qr) (s : Bool) :
  qW L s <= z6 L s := by
 have h := qE jE hL
 simp only[List.all_cons,List.all_nil,Bool.and_true,_bA,decide_eq_true_eq] at h
 have hle : qY L s <= z7 L s := by cases s <;> simp_all
 have hleQ : (qY L s : ℚ) <= (z7 L s : ℚ) := by exact_mod_cast hle
 unfold qW z6;linarith
def zG (L : List ℕ) (s : Bool) : ℕ :=
 if zr L > 0 then zr L else qY L s
lemma jz :
  zJ (fun L => [false,true].all fun s =>
   decide (z7 L s = 0 \/ (0 < qY L s /\ z7 L s % qY L s = 0))) = true := by
 decide
lemma jj :
  zJ (fun L => [false,true].all fun s =>
   if zr L + z7 L s == 0 then true
   else
    qp L 1 1 0 1 &&
    qp L (zG L s : ℤ) 84 6 10000 &&
    (!(5 ∈ L && L != [5,5,9]) || qp L (zG L s : ℤ) 84 15 1000)) = true := by
 decide
lemma j7 :
  zJ (fun L => [false,true].all fun b => [false,true].all fun s =>
   [3,4,6,8,9,10,12].all fun k => qN L b s k == 0) = true := by
 decide
def zS (L : List ℕ) : Bool :=
 match L with
 | [3,5,a] => decide (14 <= a /\ a <= 19)
 | _ => false
lemma wK {L : List ℕ} :
  zb L = true ↔ ∃ a,14 <= a /\ a <= 19 /\ L = [4,5,a] := by
 cases L with
 | nil => simp [zb]
 | cons x L1 =>
  cases L1 with
  | nil => simp [zb]
  | cons y L2 =>
   cases L2 with
   | nil => simp [zb]
   | cons a L3 =>
    cases L3 with
    | nil =>
     unfold zb
     rcases eq_or_ne x 4 with rfl | hx
     .
      rcases eq_or_ne y 5 with rfl | hy
      . simp
      .
       constructor
       . intro h;match y,hy,h with | 5,hy,_ => exact absurd rfl hy
       . rintro ⟨_,_,_,h⟩;injection h with _ h2;injection h2 with hy';exact absurd hy' hy
     .
      constructor
      . intro h;match x,hx,h with | 4,hx,_ => exact absurd rfl hx
      . rintro ⟨_,_,_,h⟩;injection h with hx';exact absurd hx' hx
    | cons _ _ => simp [zb]
lemma jF {L : List ℕ} :
  zS L = true ↔ ∃ a,14 <= a /\ a <= 19 /\ L = [3,5,a] := by
 cases L with
 | nil => simp [zS]
 | cons x L1 =>
  cases L1 with
  | nil => simp [zS]
  | cons y L2 =>
   cases L2 with
   | nil => simp [zS]
   | cons a L3 =>
    cases L3 with
    | nil =>
     unfold zS
     rcases eq_or_ne x 3 with rfl | hx
     .
      rcases eq_or_ne y 5 with rfl | hy
      . simp
      .
       constructor
       . intro h;match y,hy,h with | 5,hy,_ => exact absurd rfl hy
       . rintro ⟨_,_,_,h⟩;injection h with _ h2;injection h2 with hy';exact absurd hy' hy
     .
      constructor
      . intro h;match x,hx,h with | 3,hx,_ => exact absurd rfl hx
      . rintro ⟨_,_,_,h⟩;injection h with hx';exact absurd hx' hx
    | cons _ _ => simp [zS]
def jb (L : List ℕ) : Bool :=
 L == [4,4,5] || L == [3,4,4,5] || zb L
lemma yK :
  zJ (fun L =>
   if !(5 ∈ L) then true
   else [false,true].all fun b => [false,true].all fun s =>
    let w : ℤ := qN L b s 5
    if zb L then qp L w 84 (-521) 100000
    else if zS L then qp L w 84 38 1000
    else
     qp L w 84 0 1 &&
     (if w > 0 then qp L w 84 15 1000 else true) &&
     (if L == [4,4,5] || (L == [3,4,4,5] && !s) then qp L w 84 228 10000 else true) &&
     (if (4 ∈ L) && !(L == [3,4,4,5] && s) then qp L w 84 15 1000 else true)) = true := by
 decide
lemma wY :
  zJ (fun L =>
   if !(5 ∈ L) then true
   else
    decide ((L.filter (fun k => decide (14 <= k /\ k <= 19))).length <= 1) &&
    (if L.any (fun k => decide (14 <= k /\ k <= 19)) then zb L || zS L else true) &&
    (if decide (2 <= L.count 4) then L == [4,4,5] || L == [3,4,4,5] else true)) = true := by
 decide
def zM (L : List ℕ) : Bool := L == [4,7,8] || L == [4,7,9]
def w5 (L : List ℕ) : Bool := L == [3,7,8] || L == [3,7,9]
lemma yL :
  zJ (fun L =>
   if !(7 ∈ L) then true
   else [false,true].all fun b => [false,true].all fun s =>
    let w : ℤ := qN L b s 7
    if zM L then qp L w 84 (-57) 10000
    else if w5 L then qp L w 84 38 1000
    else
     qp L w 84 0 1 &&
     (if w > 0 then qp L w 84 12 1000 else true) &&
     (if L == [4,4,7] then qp L w 84 133 1000 else true) &&
     (if 4 ∈ L then qp L w 84 12 1000 else true)) = true := by
 decide
lemma wQ :
  zJ (fun L =>
   if !(7 ∈ L) then true
   else
    decide ((L.filter (fun k => k == 8 || k == 9)).length <= 1) &&
    (if L.any (fun k => k == 8 || k == 9) then zM L || w5 L else true) &&
    (if decide (2 <= L.count 4) then L == [4,4,7] else true)) = true := by
 decide
lemma yD :
  zJ (fun L =>
   if !(19 ∈ L) then true
   else [false,true].all fun b => [false,true].all fun s =>
    let w : ℤ := qN L b s 19
    if L == [4,5,19] then qp L w 84 (-175) 100000
    else
     qp L w 84 0 1 &&
     (if w > 0 || (4 ∈ L) || (5 ∈ L) then qp L w 84 38 1000 else true)) = true := by
 decide
lemma jG :
  zJ (fun L =>
   if !(19 ∈ L) then true
   else
    decide ((L.filter (fun k => k == 5)).length <= 1) &&
    (if 5 ∈ L then L == [4,5,19] || L == [3,5,19] else true)) = true := by
 decide
def wc (L : List ℕ) : Bool :=
 L == [3,3,13] || L == [3,4,13] || L == [4,4,13] || L == [3,3,3,13]
lemma yE :
  zJ (fun L =>
   if !(13 ∈ L) then true
   else [false,true].all fun b => [false,true].all fun s =>
    let w : ℤ := qN L b s 13
    if L == [3,11,13] then
     if b then qp L w 84 (-481) 100000 else qp L w 84 (-721) 100000
    else if wc L then qp L w 84 6735 100000
    else w == 0) = true := by
 decide
lemma wN :
  zJ (fun L =>
   if !(13 ∈ L) then true
   else
    decide ((L.filter (fun k => k == 11)).length <= 1) &&
    (if 11 ∈ L then L == [3,11,13] else true) &&
    (if decide (2 <= L.count 3) then wc L else true) &&
    (if !wc L then
     decide (L.length = 3) &&
     decide ((L.filter (fun k => decide (5 <= k /\ k <= 11))).length = 1) &&
     decide ((L.filter (fun k => k == 3 || k == 4)).length = 1)
    else true)) = true := by
 decide
def jf (N : ℕ) : Bool := decide (14 <= N /\ N <= 39 /\ N ≠ 19)
def wb (N : ℕ) (L : List ℕ) : Bool :=
 L == [3,7,N] || L == [3,8,N] || L == [3,9,N] || L == [3,10,N]
lemma yM :
  zJ (fun L =>
   [false,true].all fun b => [false,true].all fun s =>
    L.all fun N =>
     if !jf N then true
     else
      let w : ℤ := qN L b s N
      if !(3 ∈ L) then w == 0
      else if wb N L then qp L w 84 (-78) 10000
      else qp L w 84 16 1000) = true := by
 decide
lemma jZ :
  zJ (fun L =>
   match L with
   | [3,a,b] =>
     if 7 <= a /\ a <= b /\ b <= 10 then qp L (qY L false : ℤ) 84 23 1000
     else true
   | _ => true) = true := by
 decide
lemma ys :
  zJ (fun L =>
   [false,true].all fun b => [false,true].all fun s =>
    L.all fun N =>
     if !(N == 40 || N == 41) then true
     else
      let w : ℤ := qN L b s N
      if !(3 ∈ L) then w == 0
      else if L == [3,7,41] then qp L w 84 (-9) 1000
      else if L == [3,7,40] then qp L w 84 (-84) 10000
      else if L == [3,3,N] then qp L w 84 181 1000
      else if L == [3,4,N] then qp L w 84 49 1000
      else if L == [3,5,N] then qp L w 84 48 1000
      else if L == [3,6,N] || L == [3,3,3,N] then qp L w 84 148 10000
      else false) = true := by
 decide
lemma wR :
  zJ (fun L =>
   (if qL L || (match L with | [3,3,3,d] => decide (5 <= d /\ d <= 10) | _ => false) ||
     L == [3,3,3,3,5] then
    qp L (qY L false : ℤ) 84 23 1000 else true) &&
   (if L == [3,6,7] || L == [3,7,7] then
    qp L (qY L false : ℤ) 84 109 1000 else true)) = true := by
 decide
lemma jV :
  zJ (fun L =>
   L.all fun N =>
    if !(jf N || N == 40 || N == 41) then true
    else
     (if !(3 ∈ L) then (if N == 40 || N == 41 then L == [4,4,N] else true)
      else (L.length == 3) || (L == [3,3,3,N])) &&
     (if 3 ∈ L then
      (if L == [3,3,N] || L == [3,3,3,N] then true
       else decide (L.count 3 = 1))
      else true)) = true := by
 decide
lemma jg :
  zJ (fun L =>
   if !(3 <= L.count 3) then true
   else qL L || L == [3,3,3,3,5] ||
    (match L with | [3,3,3,d] => decide (5 <= d) | _ => false)) = true := by
 decide
lemma yj :
  zJ (fun L => !qT L || decide (zV L * 210 = 2 * zt L)) = true := by
 decide
def qZ (L : List ℕ) : Bool :=
 L == [3,3,11] || L == [3,4,11] || L == [3,5,11] ||
 L == [3,6,11] || L == [4,4,11] || L == [3,3,3,11]
def z0 (L : List ℕ) : Bool :=
 L == [4,5,11]
def z4 (L : List ℕ) : Bool :=
 L == [3,7,11] || L == [3,8,11] || L == [3,9,11] || L == [3,10,11]
def j5 (L : List ℕ) : Bool :=
 L == [3,11,12] || L == [4,6,11] || L == [3,3,4,11]
lemma jp :
  zJ (fun L =>
   if !(11 ∈ L) then true
   else [false,true].all fun b => [false,true].all fun s =>
    let w : ℤ := qN L b s 11
    if qZ L then qp L w 84 27 1000
    else if z0 L then qp L w 84 15 1000
    else if z4 L then qp L w 84 14 1000
    else if L == [3,11,11] then qp L w 84 279 100000
    else if L == [3,11,13] then
     if b then qp L w 84 (-361) 100000
     else qp L w 84 (-121) 100000
    else if j5 L then qp L w 84 (-200) 100000
    else false) = true := by
 decide
def zN (L : List ℕ) (s : Bool) : Bool :=
 qL L ||
 L == [3,3,11] || L == [3,3,12] || L == [4,5,6] ||
 L == [3,3,3,11] || L == [3,3,3,12] ||
 L == [3,3,4,5] || L == [3,3,4,6] || L == [3,3,4,7] ||
 (L == [3,4,4,5] && s) || L == [3,3,3,3,5] ||
 (match L with | [3,4,a] => decide (5 <= a /\ a <= 41) | _ => false) ||
 (match L with | [3,3,3,a] => decide (5 <= a /\ a <= 10) | _ => false)
lemma jO :
  zJ (fun L => [false,true].all fun s =>
   (if zN L s then qp L (qY L s : ℤ) 84 23 1000 else true) &&
   (if L == [3,3,3,5] || L == [3,3,3,7] || L == [3,3,4,7] then
    qp L (qY L s : ℤ) 84 37 1000 else true)) = true := by
 decide
lemma w4 :
  zJ (fun L =>
   (!(1 <= L.count 3 && 2 <= L.count 11) || L == [3,11,11]) &&
   !(1 <= L.count 3 && 2 <= L.count 12) &&
   !(1 <= L.count 3 && 1 <= L.count 12 && 1 <= L.count 13) &&
   !(1 <= L.count 3 && 2 <= L.count 13) &&
   !(1 <= L.count 3 && 1 <= L.count 11 && L.any (fun a => decide (14 <= a /\ a <= 19))) &&
   (!(1 <= L.count 3 && 1 <= L.count 4 && 1 <= L.count 12) || L == [3,4,12]) &&
   (!(2 <= L.count 3 && 1 <= L.count 12) || L == [3,3,12] || L == [3,3,3,12]) &&
   (!(1 <= L.count 3 && 1 <= L.count 4 && 1 <= L.count 13) || L == [3,4,13]) &&
   (!(1 <= L.count 3 && 2 <= L.count 4) || qL L || L == [3,4,4,5]) &&
   (!(1 <= L.count 3 && 1 <= L.count 4 && L.any (fun a => decide (13 <= a))) || L.length == 3) &&
   (!(1 <= L.count 3 && 1 <= L.count 4 && L.any (fun a => decide (6 <= a /\ a <= 12))) ||
    (L.length == 3) || (L.length == 4 && L.count 3 == 2)) &&
   (!(2 <= L.count 3 && 1 <= L.count 4) || qL L ||
    (match L with | [3,3,4,a] => decide (5 <= a /\ a <= 11) | _ => false)) &&
   !(1 <= L.count 4 && 2 <= (L.filter (fun a => decide (8 <= a /\ a <= 11))).length) &&
   !(2 <= L.count 3 && 1 <= L.count 13 && L.any (fun a => decide (4 <= a /\ a <= 11))) &&
   (!(2 <= L.count 3 && 1 <= L.count 11) || L == [3,3,11] || L == [3,3,3,11] || L == [3,3,4,11]) &&
   (!(1 <= L.count 4 && 1 <= L.count 5 && 1 <= L.count 6) || L == [4,5,6]) &&
   (!(1 <= L.count 3 && 1 <= L.count 4 && 1 <= L.count 5) || zp L) &&
   (!(2 <= L.count 3 && 2 <= L.count 4) || L == [3,3,4,4]) &&
   (!(2 <= L.count 3 && 1 <= L.count 7) ||
    L == [3,3,7] || L == [3,3,3,7] || L == [3,3,4,7] || L == [3,3,5,7]) &&
   (!(1 <= L.count 3 && 2 <= L.count 7) || L == [3,7,7]) &&
   (!(1 <= L.count 5 && 1 <= L.count 11) || L == [3,5,11] || L == [4,5,11]) &&
   (!(1 <= L.count 11 && L.any (fun a => decide (7 <= a /\ a <= 10))) || z4 L)) = true := by
 decide
lemma yy :
  zJ (fun L =>
   if !(5 ∈ L) then true
   else [false,true].all fun b => [false,true].all fun s =>
    decide (0 < qN L b s 5) || decide (0 < zr L) || qT L ||
    L == [3,5,40] || L == [3,5,41] || L == [3,3,3,5] ||
    L == [3,4,4,5] || L == [3,3,3,3,5]) = true := by
 decide
inductive zO : Type
 | AL | AR | BL | BR | CL | CR | D1 | D2L | D2R | D6L | D6R | D12L | D12R
 deriving DecidableEq,Repr
def yS : List zO :=
 [.AL,.AR,.BL,.BR,.CL,.CR,.D1,.D2L,.D2R,.D6L,.D6R,.D12L,.D12R]
lemma v6 (s : zO) : s ∈ yS := by
 cases s <;> decide
def zd : zO -> ℕ
 | .AL => 13 | .AR => 3 | .BL => 13 | .BR => 3 | .CL => 11 | .CR => 3
 | .D1 => 3  | .D2L => 4 | .D2R => 3 | .D6L => 6 | .D6R => 4 | .D12L => 12 | .D12R => 3
def za : zO -> ℕ
 | .AL => 3  | .AR => 13 | .BL => 3  | .BR => 13 | .CL => 3  | .CR => 11
 | .D1 => 3  | .D2L => 3 | .D2R => 4 | .D6L => 4 | .D6R => 6 | .D12L => 3  | .D12R => 12
def zT : zO -> ℤ
 | .AL | .AR => -121
 | .BL | .BR => -361
 | .CL | .CR => 279
 | _ => -200
def wP (a b : zO) : Bool :=
 if za a != zd b then false
 else match a,b with
 | .AR,x => x == .AL
 | .BR,x => x == .BL
 | x,.AL => x == .AR
 | x,.BL => x == .BR
 | .BL,x => x == .CR
 | x,.BR => x == .CL
 | .D12L,.D1 | .D1,.D12R => false
 | .D12L,.D2R | .D2L,.D12R => false
 | .D1,.D1 => false
 | .AL,.D1 | .D1,.AR => false
 | .D2L,.D2R => false
 | .AL,.AR | .D12L,.D12R | .AL,.D12R | .D12L,.AR => false
 | _,_ => true
def jc (a b c : zO) : Bool :=
 (a == .D2L && b == .D1 && c == .D2R) ||
 (a == .D1 && b == .D2R && c == .D6R) ||
 (a == .D6L && b == .D2L && c == .D1) ||
 (a == .CL && b == .D2R && c == .D6R) ||
 (a == .D6L && b == .D2L && c == .CR)
def wZ (a b c d : zO) : Bool :=
 (a == .D1 && b == .D2R && c == .D2L && d == .AR) ||
 (a == .AL && b == .D2R && c == .D2L && d == .D1) ||
 (a == .CL && b == .D2R && c == .D2L && d == .AR) ||
 (a == .AL && b == .D2R && c == .D2L && d == .CR) ||
 (a == .CL && b == .D2R && c == .D2L && d == .D1) ||
 (a == .D1 && b == .D2R && c == .D2L && d == .CR) ||
 (a == .CL && b == .AR && c == .AL && d == .CR)
lemma y6 {a b c : zO} :
  jc a b c = true ↔
   (a = .D2L /\ b = .D1 /\ c = .D2R) \/
   (a = .D1 /\ b = .D2R /\ c = .D6R) \/
   (a = .D6L /\ b = .D2L /\ c = .D1) \/
   (a = .CL /\ b = .D2R /\ c = .D6R) \/
   (a = .D6L /\ b = .D2L /\ c = .CR) := by
 simp only[jc,_bO,_bA,_bE,and_assoc,or_assoc]
lemma y7 {a b c d : zO} :
  wZ a b c d = true ↔
   (a = .D1 /\ b = .D2R /\ c = .D2L /\ d = .AR) \/
   (a = .AL /\ b = .D2R /\ c = .D2L /\ d = .D1) \/
   (a = .CL /\ b = .D2R /\ c = .D2L /\ d = .AR) \/
   (a = .AL /\ b = .D2R /\ c = .D2L /\ d = .CR) \/
   (a = .CL /\ b = .D2R /\ c = .D2L /\ d = .D1) \/
   (a = .D1 /\ b = .D2R /\ c = .D2L /\ d = .CR) \/
   (a = .CL /\ b = .AR /\ c = .AL /\ d = .CR) := by
 simp only[wZ,_bO,_bA,_bE,and_assoc,or_assoc]
def v7 : zO -> List zO
 | .AL   => [.CR,.D2R]
 | .AR   => [.AL]
 | .BL   => [.CR]
 | .BR   => [.BL]
 | .CL   => [.AR,.BR,.CR,.D1,.D2R,.D12R]
 | .CR   => [.CL]
 | .D1   => [.CR,.D2R]
 | .D2L  => [.AR,.CR,.D1]
 | .D2R  => [.D2L,.D6R]
 | .D6L  => [.D2L,.D6R]
 | .D6R  => [.D6L]
 | .D12L => [.CR]
 | .D12R => [.D12L]
lemma jA : ∀ a b : zO,wP a b = true -> b ∈ v7 a := by
 intro a b;cases a <;> cases b <;> decide
def yt (w : List zO) : Bool :=
 match w with
 | [s0,s1,s2,_,_,_,_,_,s8,s9,s10] =>
   wP s10 s0 &&
   !jc s9 s10 s0 && !jc s10 s0 s1 &&
   !wZ s8 s9 s10 s0 && !wZ s9 s10 s0 s1 && !wZ s10 s0 s1 s2
 | _ => false
def v2 (rest : List zO) (last nxt : zO) : Bool :=
 match rest with
 | prev :: _ => jc prev last nxt
 | [] => false
def v3 (rest : List zO) (last nxt : zO) : Bool :=
 match rest with
 | prev :: pprev :: _ => wZ pprev prev last nxt
 | _ => false
def yi : ℕ -> List zO -> Bool
 | 0,rev =>
   let w := rev.reverse
   !yt w || decide (30 <= (w.map zT).sum)
 | rem + 1,rev =>
   match rev with
   | [] => false
   | last :: rest =>
    (v7 last).all fun nxt =>
     if v2 rest last nxt then true
     else if v3 rest last nxt then true
     else yi rem (nxt :: last :: rest)
lemma yu : yi 10 [.D1] = true := by
 decide
lemma wr {rem : ℕ} {last nxt : zO} {rest : List zO}
  (h : yi (rem + 1) (last :: rest) = true)
  (hp : wP last nxt = true)
  (h3 : v2 rest last nxt = false)
  (h4 : v3 rest last nxt = false) :
  yi rem (nxt :: last :: rest) = true := by
 have hall := List.all_eq_true.mp h nxt (jA last nxt hp)
 simp only[h3,h4,Bool.false_eq_true,↓reduceIte] at hall
 exact hall
lemma ya (w : Fin 11 -> zO)
  (h0 : w 0 = .D1)
  (hp : ∀ i : Fin 11,wP (w i) (w ⟨(i.1 + 1) % 11,Nat.mod_lt _ (by omega)⟩) = true)
  (h3 : ∀ i : Fin 11,jc (w i) (w ⟨(i.1 + 1) % 11,Nat.mod_lt _ (by omega)⟩)
   (w ⟨(i.1 + 2) % 11,Nat.mod_lt _ (by omega)⟩) = false)
  (h4 : ∀ i : Fin 11,wZ (w i) (w ⟨(i.1 + 1) % 11,Nat.mod_lt _ (by omega)⟩)
   (w ⟨(i.1 + 2) % 11,Nat.mod_lt _ (by omega)⟩) (w ⟨(i.1 + 3) % 11,Nat.mod_lt _ (by omega)⟩) = false) :
  30 <= ∑ i : Fin 11,zT (w i) := by
 have d10 : yi 10 [w 0] = true := by rw[h0];exact yu
 have d9 := wr (nxt := w 1) d10 (hp 0) rfl rfl
 have d8 := wr (nxt := w 2) d9 (hp 1) (h3 0) rfl
 have d7 := wr (nxt := w 3) d8 (hp 2) (h3 1) (h4 0)
 have d6 := wr (nxt := w 4) d7 (hp 3) (h3 2) (h4 1)
 have d5 := wr (nxt := w 5) d6 (hp 4) (h3 3) (h4 2)
 have d4 := wr (nxt := w 6) d5 (hp 5) (h3 4) (h4 3)
 have d3 := wr (nxt := w 7) d4 (hp 6) (h3 5) (h4 4)
 have d2 := wr (nxt := w 8) d3 (hp 7) (h3 6) (h4 5)
 have d1 := wr (nxt := w 9) d2 (hp 8) (h3 7) (h4 6)
 have d0 := wr (nxt := w 10) d1 (hp 9) (h3 8) (h4 7)
 have hrev : ([w 10,w 9,w 8,w 7,w 6,w 5,w 4,w 3,w 2,w 1,w 0]).reverse =
   [w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10] := rfl
 have hcyc : yt [w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10] = true := by
  simp only[yt,_bA,Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨hp 10,h3 9⟩,h3 10⟩,h4 8⟩,h4 9⟩,h4 10⟩
 simp only[yi,hrev,hcyc,Bool.not_true,Bool.false_or,decide_eq_true_eq,
  List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at d0
 rw[Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
  Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
  Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
 exact d0
end PureComputable
section OnGraph
open Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}
noncomputable def qd (G : SimpleGraph (Fin n)) (v : Fin n) : Finset G.Dart :=
 let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
 Finset.univ.filter (fun d : G.Dart => d.fst = v)
noncomputable def q2 (rot : _P G) (F : qR rot) : Finset G.Dart :=
 let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
 Finset.univ.filter (fun d : G.Dart => qy rot d = F)
noncomputable def q4 (rot : _P G) : qR rot -> ℕ :=
 Quot.lift (_fz rot) (fun _ _ h => j3 rot ((wF rot _ _).mpr h))
lemma qa (rot : _P G) (d : G.Dart) :
  q4 rot (qy rot d) = _fz rot d := rfl
noncomputable def q0 (rot : _P G) (v : Fin n) : List ℕ :=
 ((qd G v).val.map (_fz rot)).sort (· <= ·)
abbrev _HA {n : ℕ} {G : SimpleGraph (Fin n)} (rot : _P G) := ∀ v : Fin n,q0 rot v ∈ qr
lemma q6 (v : Fin n) (d : G.Dart) : d ∈ qd G v ↔ d.fst = v := by
 unfold qd;simp
lemma q3 (rot : _P G) (F : qR rot) (d : G.Dart) :
  d ∈ q2 rot F ↔ qy rot d = F := by
 unfold q2;simp
lemma wu (v : Fin n) : (qd G v).card = Nat.card (G.neighborSet v) := by
 unfold qd
 convert zs (G := G) v
lemma zq (rot : _P G) (v : Fin n) :
  (q0 rot v).length = Nat.card (G.neighborSet v) := by
 unfold q0
 rw[Multiset.length_sort,Multiset.card_map]
 exact wu v
lemma j0 (rot : _P G) (v : Fin n) :
  (q0 rot v).Pairwise (· <= ·) :=
 Multiset.pairwise_sort _ _
lemma qu (rot : _P G) (v : Fin n) (k : ℕ) :
  k ∈ q0 rot v ↔ ∃ d : G.Dart,d.fst = v /\ _fz rot d = k := by
 unfold q0
 rw[Multiset.mem_sort,Multiset.mem_map]
 simp only[Finset.mem_val,q6]
lemma ws (rot : _P G) (v : Fin n) (k : ℕ) :
  (q0 rot v).count k = ((qd G v).filter (fun d => _fz rot d = k)).card := by
 unfold q0
 have h1 : ((((qd G v).val.map (_fz rot)).sort (· <= ·)) : Multiset ℕ) =
   (qd G v).val.map (_fz rot) := Multiset.sort_eq _ _
 have h2 : (((qd G v).val.map (_fz rot)).sort (· <= ·)).count k =
   Multiset.count k ((qd G v).val.map (_fz rot)) := by
  rw[← Multiset.coe_count,h1]
 rw[h2,Multiset.count_eq_card_filter_eq]
 have h3 : Multiset.filter (fun x => k = x) (Multiset.map (_fz rot) (qd G v).val) =
   Multiset.map (_fz rot) (Multiset.filter (fun d => _fz rot d = k) (qd G v).val) := by
  rw[Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr (fun d _ => eq_comm)
 rw[h3,Multiset.card_map]
 rfl
lemma wE (rot : _P G) (v : Fin n) (g : ℕ -> ℚ) :
  ∑ d ∈ qd G v,g (_fz rot d) = ((q0 rot v).map g).sum := by
 unfold q0
 have hcoe : ((((qd G v).val.map (_fz rot)).sort (· <= ·)) : Multiset ℕ) =
   (qd G v).val.map (_fz rot) := Multiset.sort_eq _ _
 calc
  ∑ d ∈ qd G v,g (_fz rot d)
   = (((qd G v).val.map (_fz rot)).map g).sum := by
     rw[Finset.sum_eq_multiset_sum,Multiset.map_map];rfl
  _ = (((((qd G v).val.map (_fz rot)).sort (· <= ·)) : Multiset ℕ).map g).sum := by
     rw[hcoe]
  _ = ((((qd G v).val.map (_fz rot)).sort (· <= ·)).map g).sum := by
     rw[Multiset.map_coe,Multiset.sum_coe]
lemma zD (rot : _P G) (v : Fin n) :
  curvature rot v = zY (q0 rot v) := by
 unfold curvature zY
 rw[zq]
 congr 1
 have h1 : ∑ d ∈ qd G v,(_fz rot d : ℚ)⁻¹ =
   ((q0 rot v).map (fun k : ℕ => (k : ℚ)⁻¹)).sum :=
  wE rot v (fun k => (k : ℚ)⁻¹)
 rw[← h1]
 refine Finset.sum_congr ?_ (fun _ _ => rfl)
 ext d;simp [qd]
theorem jP (rot : _P G)
  (q7 : _D3 G)
  (qA : _HF rot)
  (h41 : ∀ d : G.Dart,_fz rot d <= 41)
  (qv : _HP rot) (v : Fin n) :
  q0 rot v ∈ qr := by
 apply jt
 .
  rw[zq]
  have h1 := q7 v;have h2 := yn rot qA qv v;omega
 . exact j0 rot v
 .
  intro k hk
  obtain ⟨d,_,rfl⟩ := (qu rot v k).mp hk
  exact ⟨qA d,h41 d⟩
 . rw[← zD];exact qv v
inductive zP (rot : _P G) : Type
 | face (F : qR rot)
 | dface
 | ddface
noncomputable instance instFiniteFace (rot : _P G) : Finite (qR rot) :=
 Finite.of_surjective (qy rot) Quot.mk_surjective
noncomputable instance instFintypeFace (rot : _P G) : Fintype (qR rot) :=
 Fintype.ofFinite (qR rot)
noncomputable def jB (rot : _P G) :
  zP rot ≃ qR rot ⊕ Bool where
 toFun
  | .face F => Sum.inl F
  | .dface => Sum.inr false
  | .ddface => Sum.inr true
 invFun
  | Sum.inl F => .face F
  | Sum.inr false => .dface
  | Sum.inr true => .ddface
 left_inv := by rintro (F | _ | _) <;> rfl
 right_inv := by rintro (F | (_ | _)) <;> rfl
noncomputable instance instFintypeDFace (rot : _P G) : Fintype (zP rot) :=
 Fintype.ofEquiv (qR rot ⊕ Bool) (jB rot).symm
lemma yI (rot : _P G) (g : zP rot -> ℚ) :
  ∑ X : zP rot,g X = (∑ F : qR rot,g (.face F)) + g .dface + g .ddface := by
 have h1 : ∑ X : zP rot,g X = ∑ y : qR rot ⊕ Bool,g ((jB rot).symm y) :=
  Fintype.sum_equiv (jB rot) _ _ (fun x => by simp)
 rw[h1,Fintype.sum_sum_type,Fintype.sum_bool]
 simp only[jB,Equiv.coe_fn_symm_mk]
 ring
noncomputable def qM (rot : _P G) (t : G.Dart) : qR rot :=
 qy rot (_fs rot t).symm
noncomputable def qP (rot : _P G) (q adj : G.Dart) : qR rot :=
 if rot q = adj then qy rot (_fs rot q).symm
 else qy rot ((_fs rot)^[2] q).symm
noncomputable def z1 (rot : _P G) (q : G.Dart) : Finset (qR rot) :=
 {qy rot (_fs rot q).symm,qy rot ((_fs rot)^[2] q).symm}
noncomputable def w8 (rot : _P G) (v : Fin n) : Prop :=
 ∃ d ∈ qd G v,_fz rot d = 3 /\ q4 rot (qM rot d) = 11
noncomputable def qk (rot : _P G) (v : Fin n) : Bool :=
 decide (q0 rot v = [3,11,13] /\ w8 rot v /\
  ∃ e ∈ qd G v,
   (_fz rot e = 11 \/ _fz rot e = 13) /\
   (_fz rot (rot e) = 11 \/ _fz rot (rot e) = 13) /\
   w8 rot e.snd)
noncomputable def qf (rot : _P G) (v : Fin n) : Bool :=
 decide (q0 rot v = [3,4,4,5] /\
  ∃ t p : G.Dart,t ∈ qd G v /\ p ∈ qd G v /\
   _fz rot t = 3 /\ _fz rot p = 5 /\
   rot (rot t) = p /\
   q4 rot (qM rot t) = 11 /\
   zb (q0 rot p.snd) = false /\
   zb (q0 rot (rot.symm p).snd) = false)
noncomputable def zo (rot : _P G) (v : Fin n) (a b c : ℕ) : Finset (qR rot) :=
 if a = 3 /\ b = 3 /\ (c = 11 \/ c = 12) then
  (((qd G v).filter (fun d => _fz rot d = 3)).image (qM rot)).filter
   (fun F => q4 rot F = 11)
 else if a = 3 /\ b = 4 /\ c = 6 then
  ((qd G v).biUnion fun d =>
   if _fz rot d = 3 then {qM rot d}
   else if _fz rot d = 4 then z1 rot d
   else ∅).filter (fun F => q4 rot F = 11)
 else if a = 3 /\ b = 4 /\ 5 <= c /\ c <= 41 then
  ((qd G v).biUnion fun d =>
   if _fz rot d = 3 then {qM rot d}
   else if _fz rot d = 4 then
    ((qd G v).filter (fun t => _fz rot t = 3)).image (qP rot d)
   else ∅).filter (fun F => q4 rot F = 11)
 else if a = 3 /\ b = 6 /\ c = 7 then
  (((qd G v).filter (fun d => _fz rot d = 3)).image (qM rot)).filter
   (fun F => q4 rot F = 40 \/ q4 rot F = 41)
 else if a = 3 /\ 7 <= b /\ b <= c /\ c <= 10 then
  (((qd G v).filter (fun d => _fz rot d = 3)).image (qM rot)).filter
   (fun F => 14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19)
 else if a = 4 /\ b = 5 /\ c = 6 then
  (((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
   ((qd G v).filter (fun h => _fz rot h = 6)).image (qP rot q)).filter
   (fun F => q4 rot F = 11)
 else ∅
noncomputable def zl (rot : _P G) (v : Fin n) (a b c d : ℕ) : Finset (qR rot) :=
 if a = 3 /\ b = 3 /\ c = 3 /\ d = 5 then
  (((qd G v).filter (fun e => _fz rot e = 5)).image
   (fun e => qM rot (rot (rot e)))).filter
   (fun F => q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41)
 else if a = 3 /\ b = 3 /\ c = 3 /\ (d = 11 \/ d = 12) then
  (((qd G v).filter (fun e => _fz rot e = 3)).image (qM rot)).filter
   (fun F => q4 rot F = 11)
 else if a = 3 /\ b = 3 /\ c = 3 /\ 6 <= d /\ d <= 10 then
  (((qd G v).filter (fun e => _fz rot e = d)).image
   (fun e => qM rot (rot (rot e)))).filter
   (fun F => q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41)
 else if a = 3 /\ b = 3 /\ c = 4 /\ d = 6 then
  (((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
   if _fz rot (rot q) = 6 then {qM rot (rot.symm q)} ∪ z1 rot q
   else if _fz rot (rot.symm q) = 6 then {qM rot (rot q)} ∪ z1 rot q
   else ∅).filter (fun F => q4 rot F = 11)
 else if a = 3 /\ b = 3 /\ c = 4 /\ (d = 5 \/ d = 7) then
  (((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
   if _fz rot (rot q) = d then
    {qM rot (rot.symm q),qP rot q (rot.symm q)}
   else if _fz rot (rot.symm q) = d then
    {qM rot (rot q),qP rot q (rot q)}
   else ∅).filter (fun F => q4 rot F = 11)
 else if a = 3 /\ b = 4 /\ c = 4 /\ d = 5 then
  if qf rot v then
   ((qd G v).filter (fun t => _fz rot t = 3)).image (qM rot)
  else ∅
 else ∅
noncomputable def w0 (rot : _P G) (v : Fin n) (a b c d e : ℕ) : Finset (qR rot) :=
 if a = 3 /\ b = 3 /\ c = 3 /\ d = 3 /\ e = 5 then
  ((qd G v).filter (fun p => _fz rot p = 5)).biUnion fun p =>
   let f2 := qM rot (rot (rot p))
   let f3 := qM rot (rot (rot (rot p)))
   (if (zp (q0 rot p.snd) && (q4 rot f2 == 11)) ||
     (q4 rot f2 == 40) || (q4 rot f2 == 41) then {f2} else ∅) ∪
   (if (zp (q0 rot (rot.symm p).snd) && (q4 rot f3 == 11)) ||
     (q4 rot f3 == 40) || (q4 rot f3 == 41) then {f3} else ∅)
 else ∅
noncomputable def qj (rot : _P G) (v : Fin n) : Finset (qR rot) :=
 let L := q0 rot v
 if qL L then
  ((qd G v).biUnion fun d =>
   if _fz rot d = 4 then z1 rot d else {qM rot d}).filter
   (fun F => q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41)
 else match L with
 | [a,b,c] => zo rot v a b c
 | [a,b,c,d] => zl rot v a b c d
 | [a,b,c,d,e] => w0 rot v a b c d e
 | _ => ∅
noncomputable def q5 (rot : _P G) (d : G.Dart) : ℚ :=
 zk (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) (_fz rot d)
noncomputable def zQ (rot : _P G) (v : Fin n) : zP rot -> ℚ
 | .face F => ∑ d ∈ (qd G v).filter (fun d => qy rot d = F),q5 rot d
 | .dface => wO (q0 rot v)
 | .ddface => wi (q0 rot v)
noncomputable def z9 (rot : _P G) (v : Fin n) : zP rot -> ℚ :=
 let S := qj rot v
 let r := qW (q0 rot v) (qf rot v)
 let tot := z6 (q0 rot v) (qf rot v)
 if (S.card : ℚ) * r <= tot then
  fun X => match X with
   | .face F => if F ∈ S then r else 0
   | .dface => 0
   | .ddface => tot - (S.card : ℚ) * r
 else
  fun X => match X with
   | .ddface => tot
   | _ => 0
noncomputable def z5 (rot : _P G) (v : Fin n) (X : zP rot) : ℚ :=
 zQ rot v X + z9 rot v X
noncomputable def cv (rot : _P G) (v : Fin n) : ℚ :=
 curvature rot v - 2 / 209
noncomputable def qO (rot : _P G) (X : zP rot) : ℚ :=
 ∑ v : Fin n,cv rot v * z5 rot v X
lemma w9 (rot : _P G) (d : G.Dart) :
  0 <= q5 rot d := by
 unfold q5 zk;positivity
lemma wj (rot : _P G) (v : Fin n) (X : zP rot) :
  0 <= zQ rot v X := by
 cases X with
 | face F => exact Finset.sum_nonneg (fun d _ => w9 rot d)
 | dface => unfold zQ wO;positivity
 | ddface => unfold zQ wi;positivity
lemma wv (rot : _P G) (v : Fin n) (X : zP rot) :
  0 <= z9 rot v X := by
 unfold z9
 split_ifs with h
 .
  cases X with
  | face F =>
   dsimp only;split_ifs
   . unfold qW;positivity
   . linarith
  | dface => linarith
  | ddface => dsimp only;linarith
 .
  cases X with
  | ddface => unfold z6;positivity
  | _ => linarith
lemma yo (rot : _P G) (v : Fin n) (X : zP rot) :
  0 <= z5 rot v X :=
 add_nonneg (wj rot v X) (wv rot v X)
lemma yz (rot : _P G) (v : Fin n) :
  ∑ F : qR rot,zQ rot v (.face F) =
   ((q0 rot v).map (zk (q0 rot v) (qk rot v) (qf rot v))).sum := by
 simp only[zQ]
 have hpart : ∑ F : qR rot,
   ∑ d ∈ (qd G v).filter (fun d => qy rot d = F),q5 rot d =
   ∑ d ∈ qd G v,q5 rot d := by
  rw[← Finset.sum_fiberwise_of_maps_to (g := qy rot) (t := Finset.univ)
   (fun _ _ => _mU _)]
 rw[hpart]
 have hcongr : ∑ d ∈ qd G v,q5 rot d =
   ∑ d ∈ qd G v,zk (q0 rot v) (qk rot v) (qf rot v) (_fz rot d) := by
  refine Finset.sum_congr rfl fun d hd => ?_
  have hfst : d.fst = v := (q6 v d).mp hd
  simp only[q5,hfst]
 rw[hcongr]
 exact wE rot v _
lemma yf (rot : _P G) (v : Fin n) :
  ∑ X : zP rot,z9 rot v X = z6 (q0 rot v) (qf rot v) := by
 rw[yI]
 unfold z9
 split_ifs with h
 .
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun F : qR rot => F ∈ qj rot v)).card =
    (qj rot v).card := by
   congr 1;ext F;simp
  rw[hcard];ring
 . simp
lemma jW (rot : _P G) {v : Fin n} (hv : q0 rot v ∈ qr) :
  ∑ X : zP rot,z5 rot v X = 1 := by
 simp only[z5,Finset.sum_add_distrib]
 rw[yI,yz,yf]
 exact jN hv (qk rot v) (qf rot v)
lemma jk (rot : _P G)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qc : _HA rot) :
  ∑ X : zP rot,qO rot X = 2 * (209 - (n : ℚ)) / 209 := by
 unfold qO
 rw[Finset.sum_comm]
 have h1 : ∀ v : Fin n,∑ X : zP rot,cv rot v * z5 rot v X = cv rot v := fun v => by
  rw[← Finset.mul_sum,jW rot (qc v),mul_one]
 simp_rw[h1,cv,Finset.sum_sub_distrib,ji rot zE,
  Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring
lemma zv (rot : _P G) (F : qR rot) :
  qO rot (.face F) =
   (∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d) +
   (∑ v : Fin n,cv rot v * z9 rot v (.face F)) := by
 unfold qO z5
 simp_rw[mul_add,Finset.sum_add_distrib]
 congr 1
 simp only[zQ,Finset.mul_sum]
 have hcongr : ∀ v : Fin n,
   ∑ d ∈ (qd G v).filter (fun d => qy rot d = F),cv rot v * q5 rot d =
   ∑ d ∈ (q2 rot F).filter (fun d => d.fst = v),cv rot d.fst * q5 rot d := by
  intro v
  refine Finset.sum_congr ?_ (fun d hd => ?_)
  . ext d;simp [q6,q3,and_comm]
  .
   have hfst : d.fst = v := (_mF.mp hd).2
   rw[hfst]
 simp_rw[hcongr]
 have hfib := Finset.sum_fiberwise_of_maps_to
  (s := q2 rot F) (t := (Finset.univ : Finset (Fin n)))
  (g := fun d : G.Dart => d.fst) (f := fun d : G.Dart => cv rot d.fst * q5 rot d)
  (fun _ _ => _mU _)
 exact hfib
lemma wt (rot : _P G)
  (qA : _HF rot)
  (w : Fin n) {S : Finset G.Dart} (hS : S ⊆ qd G w) :
  curvature rot w <= 1 + ∑ d ∈ S,((_fz rot d : ℚ)⁻¹ - 1 / 2) := by
 have hcurv : curvature rot w = 1 + ∑ d ∈ qd G w,((_fz rot d : ℚ)⁻¹ - 1 / 2) := by
  have hsum : ∑ d ∈ qd G w,((_fz rot d : ℚ)⁻¹ - 1 / 2) =
    (∑ d ∈ qd G w,(_fz rot d : ℚ)⁻¹) - ((qd G w).card : ℚ) / 2 := by
   rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul];ring
  rw[hsum,wu w]
  unfold curvature
  have hGoal : 1 - (Nat.card (G.neighborSet w) : ℚ) / 2 +
    (∑ d ∈ qd G w,(_fz rot d : ℚ)⁻¹) =
    1 + ((∑ d ∈ qd G w,(_fz rot d : ℚ)⁻¹) - (Nat.card (G.neighborSet w) : ℚ) / 2) := by ring
  rw[← hGoal]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d;simp [qd]
 rw[hcurv,← Finset.sum_sdiff hS]
 have hnonpos : ∑ d ∈ qd G w \ S,((_fz rot d : ℚ)⁻¹ - 1 / 2) <= 0 := by
  refine Finset.sum_nonpos fun d _ => ?_
  have h3 : (_fz rot d : ℚ)⁻¹ <= (3 : ℚ)⁻¹ :=
   qK (by omega : 0 < 3) (qA d)
  linarith
 linarith
lemma y0 (rot : _P G)
  (qA : _HF rot)
  (qv : _HP rot)
  (w : Fin n) {d₁ d₂ d₃ : G.Dart}
  (h1 : d₁ ∈ qd G w) (h2 : d₂ ∈ qd G w) (h3 : d₃ ∈ qd G w)
  (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
  (hs1 : 4 <= _fz rot d₁) (hs2 : 11 <= _fz rot d₂) (hs3 : 11 <= _fz rot d₃) :
  False := by
 have hsub : ({d₁,d₂,d₃} : Finset G.Dart) ⊆ qd G w := by
  intro d hd;simp only[_mN,_mS] at hd
  rcases hd with rfl | rfl | rfl <;> assumption
 have hle := wt rot qA w hsub
 rw[Finset.sum_insert (by simp [h12,h13]),Finset.sum_insert (by simp [h23]),
  Finset.sum_singleton] at hle
 have hi1 := qK (by omega : 0 < 4) hs1
 have hi2 := qK (by omega : 0 < 11) hs2
 have hi3 := qK (by omega : 0 < 11) hs3
 have hp := qv w
 linarith
lemma jQ (rot : _P G)
  (qA : _HF rot)
  (qv : _HP rot)
  (w : Fin n) {d₁ d₂ d₃ d₄ : G.Dart}
  (h1 : d₁ ∈ qd G w) (h2 : d₂ ∈ qd G w) (h3 : d₃ ∈ qd G w) (h4 : d₄ ∈ qd G w)
  (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h14 : d₁ ≠ d₄)
  (h23 : d₂ ≠ d₃) (h24 : d₂ ≠ d₄) (h34 : d₃ ≠ d₄)
  (hs3 : 11 <= _fz rot d₃) (hs4 : 11 <= _fz rot d₄) :
  False := by
 have hsub : ({d₁,d₂,d₃,d₄} : Finset G.Dart) ⊆ qd G w := by
  intro d hd;simp only[_mN,_mS] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> assumption
 have hle := wt rot qA w hsub
 rw[Finset.sum_insert (by simp [h12,h13,h14]),
  Finset.sum_insert (by simp [h23,h24]),
  Finset.sum_insert (by simp [h34]),
  Finset.sum_singleton] at hle
 have hi1 := qK (by omega : 0 < 3) (qA d₁)
 have hi2 := qK (by omega : 0 < 3) (qA d₂)
 have hi3 := qK (by omega : 0 < 11) hs3
 have hi4 := qK (by omega : 0 < 11) hs4
 have hp := qv w
 linarith
lemma zj (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (d : G.Dart) : rot d ≠ d := by
 intro heq
 have h1 : rot^[1] d = rot^[0] d := by simpa using heq
 have hd3 := q7 d.fst
 have := zI rot q1 d (by omega) (by omega) h1
 omega
lemma zK (rot : _P G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {q : G.Dart} (hq : _fz rot q = 4)
  (h1 : 11 <= q4 rot (qy rot (_fs rot q).symm))
  (h2 : 11 <= q4 rot (qy rot ((_fs rot)^[2] q).symm)) :
  qy rot (_fs rot q).symm = qy rot ((_fs rot)^[2] q).symm := by
 by_contra hne
 set f := _fs rot
 set w := (f q).snd
 set d₁ := f (f q)
 set d₂ := (f q).symm
 set d₃ := rot (f (f q))
 have hd1_fst : d₁.fst = w := qS rot q1 (f q)
 have hd2_fst : d₂.fst = w := rfl
 have hd3_fst : d₃.fst = w := by rw[qx rot q1];exact hd1_fst
 have hs1 : _fz rot d₁ = 4 := by
  rw[qo,qo,hq]
 have hs2 : 11 <= _fz rot d₂ := h1
 have hs3 : 11 <= _fz rot d₃ := by
  change 11 <= _fz rot (rot (f (f q)))
  rw[qh]
  exact h2
 have hf3 : qy rot d₃ = qy rot ((_fs rot)^[2] q).symm := by
  exact zA rot (f (f q))
 have h12 : d₁ ≠ d₂ := by intro h;rw[h] at hs1;omega
 have h13 : d₁ ≠ d₃ := by intro h;rw[h] at hs1;omega
 have h23 : d₂ ≠ d₃ := by intro h;apply hne;rw[← hf3,← h]
 exact y0 rot qA qv w
  ((q6 w d₁).mpr hd1_fst)
  ((q6 w d₂).mpr hd2_fst)
  ((q6 w d₃).mpr hd3_fst)
  h12 h13 h23 (by omega) hs2 hs3
noncomputable def z8 (rot : _P G) (d : G.Dart) : G.Dart :=
 if _fz rot d = 4 then (_fs rot)^[2] d else _fs rot d
lemma ju (rot : _P G) {d : G.Dart}
  (hd : _fz rot (rot d) = 3 \/ _fz rot (rot d) = 4) :
  _fs rot (z8 rot (rot d)) = d.symm := by
 have hfs : _fs rot d.symm = rot d := by
  change rot d.symm.symm = rot d
  rw[SimpleGraph.Dart.symm_symm]
 have hsz : _fz rot d.symm = _fz rot (rot d) := (qh rot d).symm
 have hcyc := qq rot d.symm
 rw[hsz] at hcyc
 unfold z8
 rcases hd with h3 | h4
 .
  rw[if_neg (by omega)]
  rw[h3] at hcyc
  rw[Function.iterate_succ_apply,hfs] at hcyc
  simpa[Function.iterate_succ_apply'] using hcyc
 .
  rw[if_pos h4]
  rw[h4] at hcyc
  rw[Function.iterate_succ_apply,hfs,Function.iterate_succ_apply'] at hcyc
  exact hcyc
lemma zB (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {d : G.Dart} (hd1 : _fz rot d <= 4)
  (hd2 : _fz rot (rot d) = 3 \/ _fz rot (rot d) = 4)
  (hge1 : 11 <= q4 rot (qy rot (_fs rot d).symm))
  (hge2 : 11 <= q4 rot (qy rot (z8 rot (rot d)).symm)) :
  qy rot (_fs rot d).symm = qy rot (z8 rot (rot d)).symm := by
 by_contra hne
 set w := d.snd
 set x := z8 rot (rot d)
 have hfx : _fs rot x = d.symm := ju rot hd2
 have hx_snd : x.snd = w := by
  have := qS rot q1 x
  rw[hfx] at this;exact this.symm
 set d₁ := d.symm
 set d₂ := _fs rot d
 set d₃ := rot (_fs rot d)
 set d₄ := x.symm
 have hd1_fst : d₁.fst = w := rfl
 have hd2_fst : d₂.fst = w := qS rot q1 d
 have hd3_fst : d₃.fst = w := by rw[qx rot q1];exact hd2_fst
 have hd4_fst : d₄.fst = w := hx_snd
 have hs1 : _fz rot d₁ <= 4 := by
  rw[← qh];omega
 have hs2 : _fz rot d₂ <= 4 := by
  rw[qo];exact hd1
 have hs3 : 11 <= _fz rot d₃ := by
  change 11 <= _fz rot (rot (_fs rot d))
  rw[qh];exact hge1
 have hs4 : 11 <= _fz rot d₄ := hge2
 have h12 : d₁ ≠ d₂ := by
  intro h;exact zj rot q7 q1 d₁ h.symm
 have h13 : d₁ ≠ d₃ := by intro h;rw[h] at hs1;omega
 have h14 : d₁ ≠ d₄ := by intro h;rw[h] at hs1;omega
 have h23 : d₂ ≠ d₃ := by intro h;rw[h] at hs2;omega
 have h24 : d₂ ≠ d₄ := by intro h;rw[h] at hs2;omega
 have h34 : d₃ ≠ d₄ := by
  intro h;apply hne
  have hf3 : qy rot d₃ = qy rot (_fs rot d).symm :=
   zA rot (_fs rot d)
  rw[← hf3,h]
 exact jQ rot qA qv w
  ((q6 w d₁).mpr hd1_fst)
  ((q6 w d₂).mpr hd2_fst)
  ((q6 w d₃).mpr hd3_fst)
  ((q6 w d₄).mpr hd4_fst)
  h12 h13 h14 h23 h24 h34 hs3 hs4
lemma j9 {α : Type*} [DecidableEq α]
  (L : List (Option α)) (hlen : L.length <= 7)
  (hadj : ∀ i : Fin L.length,∀ a b,
   L[i.1]'i.2 = some a ->
   L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = some b -> a = b) :
  (L.filterMap id).toFinset.card <= 3 := by
 set S := (L.filterMap id).toFinset
 by_cases hS : S.card <= 1
 . omega
 have hm : 0 < L.length := by
  by_contra h0
  have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil;simp [S] at hS
 have hex : ∀ a ∈ S,∃ i : Fin L.length,
   L[i.1]'i.2 = some a /\ L[(i.1 + 1) % L.length]'(Nat.mod_lt _ hm) = none := by
  intro a ha
  have haL : some a ∈ L := by
   have : a ∈ L.filterMap id := List.mem_toFinset.mp ha
   rw[List.mem_filterMap] at this
   obtain ⟨o,hoL,ho⟩ := this
   cases o with
   | none => simp at ho
   | some x => simp at ho;subst ho;exact hoL
  have hnotall : ∃ j : Fin L.length,L[j.1]'j.2 ≠ some a := by
   have hgt1 : 1 < S.card := by omega
   obtain ⟨b,hbS,hba⟩ := Finset.exists_mem_ne hgt1 a
   have hbL : some b ∈ L := by
    have : b ∈ L.filterMap id := List.mem_toFinset.mp hbS
    rw[List.mem_filterMap] at this
    obtain ⟨o,hoL,ho⟩ := this
    cases o with
    | none => simp at ho
    | some x => simp at ho;subst ho;exact hoL
   obtain ⟨j,hj⟩ := List.mem_iff_get.mp hbL
   simp only[List.get_eq_getElem] at hj
   exact ⟨j,by intro heq;rw[hj] at heq;exact hba (Option.some.inj heq)⟩
  obtain ⟨i₀,hi₀⟩ := List.mem_iff_get.mp haL
  have hex_step : ∃ i : Fin L.length,
    L[i.1]'i.2 = some a /\ L[(i.1 + 1) % L.length]'(Nat.mod_lt _ hm) ≠ some a := by
   by_contra hno
   push Not at hno
   have hall : ∀ r : ℕ,L[(i₀.1 + r) % L.length]'(Nat.mod_lt _ hm) = some a := by
    intro r
    induction r with
    | zero =>
     have hmod : i₀.1 % L.length = i₀.1 := Nat.mod_eq_of_lt i₀.2
     simpa[hmod] using hi₀
    | succ r ih =>
     have hstep := hno ⟨(i₀.1 + r) % L.length,Nat.mod_lt _ hm⟩ ih
     have hmod : ((i₀.1 + r) % L.length + 1) % L.length = (i₀.1 + (r + 1)) % L.length := by
      rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod,Nat.add_assoc]
     simpa[hmod] using hstep
   obtain ⟨j,hj⟩ := hnotall
   have hreach := hall (j.1 + L.length - i₀.1)
   have hmod : (i₀.1 + (j.1 + L.length - i₀.1)) % L.length = j.1 := by
    have hi0lt : i₀.1 < L.length := i₀.2
    have hsum : i₀.1 + (j.1 + L.length - i₀.1) = j.1 + L.length := by omega
    rw[hsum,Nat.add_mod_right,Nat.mod_eq_of_lt j.2]
   apply hj
   simpa[hmod] using hreach
  obtain ⟨i,hi1,hi2⟩ := hex_step
  refine ⟨i,hi1,?_⟩
  cases hnext : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ hm) with
  | none => rfl
  | some b =>
   have hab := hadj i a b hi1 hnext
   subst hab
   exact absurd hnext hi2
 choose idx hidx1 hidx2 using hex
 let g1 : α -> Fin L.length := fun a => if h : a ∈ S then idx a h else ⟨0,hm⟩
 let g2 : α -> Fin L.length := fun a => ⟨((g1 a).1 + 1) % L.length,Nat.mod_lt _ hm⟩
 have hg1_inj : Set.InjOn g1 S := by
  intro a ha b hb hab
  have haS : a ∈ S := ha
  have hbS : b ∈ S := hb
  have h1 := hidx1 a haS
  have h2 := hidx1 b hbS
  simp only[g1,dif_pos haS,dif_pos hbS] at hab
  rw[hab] at h1
  exact Option.some.inj (h1.symm.trans h2)
 have hg2_inj : Set.InjOn g2 S := by
  intro a ha b hb hab
  apply hg1_inj ha hb
  have hval : ((g1 a).1 + 1) % L.length = ((g1 b).1 + 1) % L.length := congrArg Fin.val hab
  ext
  have ha' := (g1 a).2;have hb' := (g1 b).2
  by_cases h1 : (g1 a).1 + 1 = L.length <;> by_cases h2 : (g1 b).1 + 1 = L.length
  . omega
  . rw[h1,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at hval;omega
  . rw[h2,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at hval;omega
  . rw[Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hval;omega
 have hdisj : Disjoint (S.image g1) (S.image g2) := by
  rw[Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨a,ha,rfl⟩ := _mI.mp hx1
  obtain ⟨b,hb,hba⟩ := _mI.mp hx2
  have h1 : L[(g1 a).1]'(g1 a).2 = some a := by simp only[g1,dif_pos ha];exact hidx1 a ha
  have h2 : L[(g2 b).1]'(g2 b).2 = none := by simp only[g2,g1,dif_pos hb];exact hidx2 b hb
  have h1' : L[(g2 b).1]'(g2 b).2 = some a := by simpa[hba] using h1
  rw[h1'] at h2
  simp at h2
 have hcard1 : (S.image g1).card = S.card := Finset.card_image_of_injOn hg1_inj
 have hcard2 : (S.image g2).card = S.card := Finset.card_image_of_injOn hg2_inj
 have hunion : (S.image g1 ∪ S.image g2).card <= Fintype.card (Fin L.length) :=
  Finset.card_le_univ _
 rw[Finset.card_union_of_disjoint hdisj,hcard1,hcard2,Fintype.card_fin] at hunion
 omega
lemma qm (rot : _P G) (v : Fin n) (k : ℕ)
  (hcnt : (q0 rot v).count k = 1) :
  ∃ d : G.Dart,d ∈ qd G v /\ _fz rot d = k /\
   (qd G v).filter (fun e => _fz rot e = k) = {d} := by
 have hcard : ((qd G v).filter (fun e => _fz rot e = k)).card = 1 := by
  rw[← ws,hcnt]
 obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hcard
 have hmem : d ∈ (qd G v).filter (fun e => _fz rot e = k) := by rw[hd];simp
 obtain ⟨h1,h2⟩ := _mF.mp hmem
 exact ⟨d,h1,h2,hd⟩
lemma zL (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (d : G.Dart) : rot (rot d) ≠ d := by
 intro heq
 have h1 : rot^[2] d = rot^[0] d := by simpa using heq
 have hd3 := q7 d.fst
 have := zI rot q1 d (by omega) (by omega) h1
 omega
lemma zW (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {t q : G.Dart} (ht : _fz rot t = 3) (hq : _fz rot q = 4)
  (hadj : rot q = t \/ rot t = q)
  (h1 : 11 <= q4 rot (qM rot t))
  (h2 : 11 <= q4 rot (qP rot q t)) :
  qM rot t = qP rot q t := by
 rcases hadj with hqt | htq
 .
  unfold qP at h2 ⊢
  rw[if_pos hqt] at h2 ⊢
  have hlast : z8 rot (rot q) = _fs rot t := by
   unfold z8;rw[hqt,if_neg (by omega)]
  have heq := zB rot q7 q1 qA qv (d := q)
   (by omega) (Or.inl (by rw[hqt];exact ht)) h2 (by rw[hlast];exact h1)
  rw[hlast] at heq
  exact heq.symm
 .
  have hne : rot q ≠ t := by
   intro h;exact zL rot q7 q1 t (by rw[htq,h])
  unfold qP at h2 ⊢
  rw[if_neg hne] at h2 ⊢
  have hlast : z8 rot (rot t) = (_fs rot)^[2] q := by
   unfold z8;rw[htq,if_pos hq]
  have heq := zB rot q7 q1 qA qv (d := t)
   (by omega) (Or.inr (by rw[htq];exact hq)) h1 (by rw[hlast];exact h2)
  rw[hlast] at heq
  exact heq
lemma wS {β : Type*} (R : β -> β -> Prop) :
  ∀ (blocks : List (List β))
   (hne : ∀ b ∈ blocks,b ≠ []),
   (∀ b ∈ blocks,List.IsChain R b) ->
   (∀ i (hi : i + 1 < blocks.length),
    R (blocks[i].getLast (hne _ (List.getElem_mem _)))
     (blocks[i + 1].head (hne _ (List.getElem_mem _)))) ->
   List.IsChain R blocks.flatten
 | [],_,_,_ => by simp
 | [b],_,hch,_ => by simp [hch b (by simp)]
 | b₁ :: b₂ :: rest,hne,hch,hcross => by
  have hb1_ne : b₁ ≠ [] := hne b₁ (by simp)
  have hb2_ne : b₂ ≠ [] := hne b₂ (by simp)
  have htail_ch : List.IsChain R (b₂ :: rest).flatten :=
   wS R (b₂ :: rest)
    (fun b hb => hne b (List.mem_cons_of_mem _ hb))
    (fun b hb => hch b (List.mem_cons_of_mem _ hb))
    (fun i hi => by
     have := hcross (i + 1) (by simp at hi ⊢;omega)
     simpa using this)
  have htail_ne : (b₂ :: rest).flatten ≠ [] := by
   simp [hb2_ne]
  have hhead : (b₂ :: rest).flatten.head htail_ne = b₂.head hb2_ne := by
   cases b₂ with
   | nil => exact absurd rfl hb2_ne
   | cons x xs => rfl
  rw[List.flatten_cons,List.isChain_append]
  refine ⟨hch b₁ (by simp),htail_ch,?_⟩
  intro x hx y hy
  have hx' : x = b₁.getLast hb1_ne := Option.some.inj (by rw[← hx,List.getLast?_eq_some_getLast hb1_ne])
  have hy' : y = (b₂ :: rest).flatten.head htail_ne :=
   Option.some.inj (by rw[← hy,List.head?_eq_some_head htail_ne])
  rw[hx',hy',hhead]
  simpa using hcross 0 (by simp)
lemma jl {β : Type*} :
  ∀ (blocks : List (List β)) (hne : ∀ b ∈ blocks,b ≠ []) (hb : blocks ≠ [])
   (hf : blocks.flatten ≠ []),
   blocks.flatten.getLast hf = (blocks.getLast hb).getLast (hne _ (List.getLast_mem hb))
 | [],_,hb,_ => absurd rfl hb
 | [b],_,_,_ => by simp
 | b₁ :: b₂ :: rest,hne,_,hf => by
  have hbs_ne : (b₂ :: rest).flatten ≠ [] := by
   have hb2 := hne b₂ (by simp)
   simp [hb2]
  have hopt : (b₁ :: b₂ :: rest).flatten.getLast? = (b₂ :: rest).flatten.getLast? := by
   rw[List.flatten_cons,List.getLast?_append_of_ne_nil _ hbs_ne]
  rw[List.getLast?_eq_some_getLast hf,List.getLast?_eq_some_getLast hbs_ne] at hopt
  have hstep := Option.some.inj hopt
  rw[hstep,jl (b₂ :: rest) (fun x hx => hne x (List.mem_cons_of_mem _ hx)) (by simp) hbs_ne]
  simp only[List.getLast_cons_cons]
lemma yk {β : Type*} :
  ∀ (blocks : List (List β)) (hne : ∀ b ∈ blocks,b ≠ []) (hb : blocks ≠ [])
   (hf : blocks.flatten ≠ []),
   blocks.flatten.head hf = (blocks.head hb).head (hne _ (List.head_mem hb))
 | [],_,hb,_ => absurd rfl hb
 | b :: bs,hne,_,_ => by
  have hbne : b ≠ [] := hne b (by simp)
  cases b with
  | nil => exact absurd rfl hbne
  | cons x xs => simp
lemma yg (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr)
  (hTS : qL (q0 rot v) = true) :
  (qj rot v).card <= 3 := by
 have hts_sz : ∀ d ∈ qd G v,_fz rot d = 3 \/ _fz rot d = 4 := by
  intro d hd
  have hmem : _fz rot d ∈ q0 rot v :=
   (qu rot v _).mpr ⟨d,(q6 v d).mp hd,rfl⟩
  unfold qL at hTS
  rw[List.all_eq_true] at hTS
  have := hTS _ hmem
  simp at this
  exact this
 have hcard_pos : 0 < (qd G v).card := by
  rw[wu];have := q7 v;omega
 obtain ⟨d₀,hd₀⟩ := Finset.card_pos.mp hcard_pos
 have hd0_fst : d₀.fst = v := (q6 v d₀).mp hd₀
 set k := Nat.card (G.neighborSet v)
 have hk_pos : 0 < k := by have := q7 v;omega
 let tsBlock : G.Dart -> List G.Dart := fun d =>
  if _fz rot d = 4 then [(_fs rot)^[2] d,_fs rot d]
  else [_fs rot d]
 let blocks : List (List G.Dart) := (List.range k).map (fun i => tsBlock (rot^[i] d₀))
 let L_darts : List G.Dart := blocks.flatten
 let optFace : G.Dart -> Option (qR rot) := fun e =>
  let F := qy rot e.symm
  if q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41 then some F else none
 let L_opt : List (Option (qR rot)) := L_darts.map optFace
 have hsub : qj rot v ⊆ (L_opt.filterMap id).toFinset := by
  intro F hF
  unfold qj at hF
  rw[if_pos hTS] at hF
  obtain ⟨hFbi,hFsz⟩ := _mF.mp hF
  obtain ⟨d,hd,hFd⟩ := _mB.mp hFbi
  have hd_fst : d.fst = d₀.fst := by rw[(q6 v d).mp hd,hd0_fst]
  obtain ⟨i,hi,hid⟩ := zR rot q1 hd_fst
  have hi' : i < k := by simpa[k,hd0_fst] using hi
  have hex_e : ∃ e ∈ tsBlock d,qy rot e.symm = F := by
   dsimp only[tsBlock]
   split_ifs at hFd ⊢ with h4
   .
    simp only[z1,_mN,_mS] at hFd
    rcases hFd with rfl | rfl
    . exact ⟨_fs rot d,by simp,rfl⟩
    . exact ⟨(_fs rot)^[2] d,by simp,rfl⟩
   .
    simp only[_mS] at hFd
    exact ⟨_fs rot d,by simp,hFd.symm⟩
  obtain ⟨e,he,heF⟩ := hex_e
  have heL : e ∈ L_darts := by
   rw[List.mem_flatten]
   refine ⟨tsBlock d,?_,he⟩
   rw[List.mem_map]
   exact ⟨i,List.mem_range.mpr hi',by rw[hid]⟩
  rw[List.mem_toFinset,List.mem_filterMap]
  refine ⟨some F,?_,rfl⟩
  rw[List.mem_map]
  refine ⟨e,heL,?_⟩
  simp only[optFace,heF,if_pos hFsz]
 have hlen : L_opt.length <= 7 := by
  have hlen1 : L_opt.length = L_darts.length := List.length_map _
  rw[hlen1,List.length_flatten]
  have hmap_len : blocks.map List.length =
    (List.range k).map (fun i => if _fz rot (rot^[i] d₀) = 4 then 2 else 1) := by
   simp only[blocks,List.map_map]
   congr 1;funext i;dsimp only[Function.comp,tsBlock];split_ifs <;> rfl
  rw[hmap_len]
  have hsum_eq : ∀ m : ℕ,((List.range m).map (fun i => if _fz rot (rot^[i] d₀) = 4 then 2 else 1)).sum =
    ∑ i ∈ Finset.range m,(if _fz rot (rot^[i] d₀) = 4 then 2 else 1) := by
   intro m
   induction m with
   | zero => simp
   | succ m ih =>
    rw[List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
     List.sum_cons,List.sum_nil,add_zero,ih,Finset.sum_range_succ]
  have hsum_k := hsum_eq k
  have hsum_darts : (∑ i ∈ Finset.range k,(if _fz rot (rot^[i] d₀) = 4 then 2 else 1)) =
    ∑ d ∈ qd G v,(if _fz rot d = 4 then 2 else 1) := by
   have himg : qd G v = (Finset.range k).image (fun i => rot^[i] d₀) := by
    have hda := j8 rot q1 d₀
    rw[hd0_fst] at hda
    convert hda using 1
    ext d;simp [qd]
   rw[himg,Finset.sum_image]
   intro i hi j hj hij
   exact zI rot q1 d₀ (by rw[hd0_fst];exact _mR.mp hi)
    (by rw[hd0_fst];exact _mR.mp hj) hij
  have hq_eq : ((∑ d ∈ qd G v,(if _fz rot d = 4 then (2 : ℕ) else 1) : ℕ) : ℚ) =
    (((q0 rot v).map (fun s => if s == 4 then (2 : ℕ) else 1)).sum : ℚ) := by
   rw[Nat.cast_sum]
   have h1 := wE rot v (fun s => ((if s == 4 then (2 : ℕ) else 1 : ℕ) : ℚ))
   have h2 : ((q0 rot v).map (fun s => ((if s == 4 then (2 : ℕ) else 1 : ℕ) : ℚ))).sum =
     (((q0 rot v).map (fun s => if s == 4 then (2 : ℕ) else 1)).sum : ℚ) := by
    generalize q0 rot v = L0
    induction L0 with
    | nil => simp
    | cons x xs ih => simp only[List.map_cons,List.sum_cons,Nat.cast_add,ih]
   rw[← h2,← h1]
   refine Finset.sum_congr rfl fun d _ => ?_
   by_cases h4 : _fz rot d = 4 <;> simp [h4]
  have hnat_eq : (∑ d ∈ qd G v,(if _fz rot d = 4 then (2 : ℕ) else 1)) =
    ((q0 rot v).map (fun s => if s == 4 then (2 : ℕ) else 1)).sum := by
   exact_mod_cast hq_eq
  have hle7 : ((q0 rot v).map (fun s => if s == 4 then 2 else 1)).sum <= 7 :=
   of_decide_eq_true (by simpa[hTS] using qE jr qc)
  omega
 let R : G.Dart -> G.Dart -> Prop := fun e₁ e₂ =>
  ∀ F₁ F₂,optFace e₁ = some F₁ -> optFace e₂ = some F₂ -> F₁ = F₂
 have hR_same : ∀ d ∈ qd G v,_fz rot d = 4 ->
   R ((_fs rot)^[2] d) (_fs rot d) := by
  intro d _ h4 F₁ F₂ h1 h2
  simp only[optFace] at h1 h2
  by_cases hs1 : q4 rot (qy rot ((_fs rot)^[2] d).symm) = 11 \/
    q4 rot (qy rot ((_fs rot)^[2] d).symm) = 40 \/
    q4 rot (qy rot ((_fs rot)^[2] d).symm) = 41
  .
   rw[if_pos hs1] at h1
   by_cases hs2 : q4 rot (qy rot (_fs rot d).symm) = 11 \/
     q4 rot (qy rot (_fs rot d).symm) = 40 \/
     q4 rot (qy rot (_fs rot d).symm) = 41
   .
    rw[if_pos hs2] at h2
    have hF1 : qy rot ((_fs rot)^[2] d).symm = F₁ := Option.some.inj h1
    have hF2 : qy rot (_fs rot d).symm = F₂ := Option.some.inj h2
    rw[← hF1,← hF2]
    exact (zK rot q1 qA qv h4 (by omega) (by omega)).symm
   . rw[if_neg hs2] at h2;simp at h2
  . rw[if_neg hs1] at h1;simp at h1
 have hR_cross : ∀ d ∈ qd G v,
   R (_fs rot d) (z8 rot (rot d)) := by
  intro d hd F₁ F₂ h1 h2
  simp only[optFace] at h1 h2
  by_cases hs1 : q4 rot (qy rot (_fs rot d).symm) = 11 \/
    q4 rot (qy rot (_fs rot d).symm) = 40 \/
    q4 rot (qy rot (_fs rot d).symm) = 41
  .
   rw[if_pos hs1] at h1
   by_cases hs2 : q4 rot (qy rot (z8 rot (rot d)).symm) = 11 \/
     q4 rot (qy rot (z8 rot (rot d)).symm) = 40 \/
     q4 rot (qy rot (z8 rot (rot d)).symm) = 41
   .
    rw[if_pos hs2] at h2
    have hF1 : qy rot (_fs rot d).symm = F₁ := Option.some.inj h1
    have hF2 : qy rot (z8 rot (rot d)).symm = F₂ := Option.some.inj h2
    have hd1 : _fz rot d <= 4 := by rcases hts_sz d hd with h | h <;> omega
    have hrotd_mem : rot d ∈ qd G v := by
     rw[q6,qx rot q1];exact (q6 v d).mp hd
    have hd2 : _fz rot (rot d) = 3 \/ _fz rot (rot d) = 4 := hts_sz (rot d) hrotd_mem
    rw[← hF1,← hF2]
    exact zB rot q7 q1 qA qv hd1 hd2 (by omega) (by omega)
   . rw[if_neg hs2] at h2;simp at h2
  . rw[if_neg hs1] at h1;simp at h1
 have hblocks_ne : ∀ b ∈ blocks,b ≠ [] := by
  intro b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  dsimp only[tsBlock];split_ifs <;> simp
 have htsBlock_head : ∀ d : G.Dart,(tsBlock d).head (by dsimp [tsBlock];split_ifs <;> simp) =
   z8 rot d := fun d => by
  dsimp [tsBlock,z8];split_ifs <;> rfl
 have htsBlock_last : ∀ d : G.Dart,(tsBlock d).getLast (by dsimp [tsBlock];split_ifs <;> simp) =
   _fs rot d := fun d => by
  dsimp [tsBlock];split_ifs <;> rfl
 have hchain : List.IsChain R L_darts := by
  apply wS R blocks hblocks_ne
  .
   intro b hb
   obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
   have hmem_i : rot^[i] d₀ ∈ qd G v := by
    rw[q6,w6 rot q1,hd0_fst]
   dsimp only[tsBlock]
   split_ifs with h4
   .
    simp only[List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact hR_same _ hmem_i h4
   . simp
  .
   intro i hi
   have hbi : blocks[i] = tsBlock (rot^[i] d₀) := by simp [blocks]
   have hbi1 : blocks[i + 1] = tsBlock (rot^[i + 1] d₀) := by simp [blocks]
   have hmem_i : rot^[i] d₀ ∈ qd G v := by
    rw[q6,w6 rot q1,hd0_fst]
   have h1 : blocks[i].getLast (hblocks_ne _ (List.getElem_mem _)) =
     _fs rot (rot^[i] d₀) := by
    simpa[hbi] using htsBlock_last (rot^[i] d₀)
   have h2 : blocks[i + 1].head (hblocks_ne _ (List.getElem_mem _)) =
     z8 rot (rot (rot^[i] d₀)) := by
    have hstep := (htsBlock_head (rot^[i + 1] d₀)).trans
     (congrArg (z8 rot) (Function.iterate_succ_apply' (⇑rot) i d₀))
    simpa[hbi1] using hstep
   rw[h1,h2]
   exact hR_cross (rot^[i] d₀) hmem_i
 have hLne : L_darts ≠ [] := by
  intro h0
  have hbm : tsBlock d₀ ∈ blocks := by
   rw[List.mem_map]
   exact ⟨0,List.mem_range.mpr hk_pos,by simp⟩
  have := hblocks_ne _ hbm
  have hsub0 : tsBlock d₀ = [] := by
   cases hb : tsBlock d₀ with
   | nil => rfl
   | cons x xs =>
    exfalso
    have hx : x ∈ L_darts := List.mem_flatten.mpr ⟨tsBlock d₀,hbm,by simp [hb]⟩
    rw[h0] at hx;simp at hx
  exact this hsub0
 have hwrap : R (L_darts.getLast hLne) (L_darts.head hLne) := by
  have hblocks_ne' : blocks ≠ [] := by simp [blocks,hk_pos.ne']
  have hlast_eq : L_darts.getLast hLne = _fs rot (rot^[k - 1] d₀) := by
   have h1 : blocks.getLast hblocks_ne' = tsBlock (rot^[k - 1] d₀) := by
    rw[List.getLast_eq_getElem];simp [blocks]
   rw[jl blocks hblocks_ne hblocks_ne' hLne]
   simpa[h1] using htsBlock_last (rot^[k - 1] d₀)
  have hhead_eq : L_darts.head hLne = z8 rot (rot (rot^[k - 1] d₀)) := by
   have hrotk : rot (rot^[k - 1] d₀) = d₀ := by
    have hk1 : (k - 1) + 1 = k := by omega
    have hiter := zx rot q1 d₀
    rw[hd0_fst] at hiter
    calc
     (⇑rot) ((⇑rot)^[k - 1] d₀) = (⇑rot)^[(k - 1) + 1] d₀ :=
       (Function.iterate_succ_apply' (⇑rot) (k - 1) d₀).symm
     _ = (⇑rot)^[k] d₀ := by rw[hk1]
     _ = d₀ := hiter
   rw[hrotk]
   have h1 : blocks.head hblocks_ne' = tsBlock d₀ := by
    rw[List.head_eq_getElem];simp [blocks]
   rw[yk blocks hblocks_ne hblocks_ne' hLne]
   simpa[h1] using htsBlock_head d₀
  rw[hlast_eq,hhead_eq]
  exact hR_cross (rot^[k - 1] d₀) (by rw[q6,w6 rot q1,hd0_fst])
 have hadj_opt : ∀ i : Fin L_opt.length,∀ a b,
   L_opt[i.1]'i.2 = some a ->
   L_opt[(i.1 + 1) % L_opt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = some b ->
   a = b := by
  intro i a b ha hb
  have hlen_eq : L_opt.length = L_darts.length := List.length_map _
  have hi : i.1 < L_darts.length := hlen_eq ▸ i.2
  have hpos_d : 0 < L_darts.length := Nat.zero_lt_of_lt hi
  have ha' : optFace L_darts[i.1] = some a := by
   simpa[L_opt] using ha
  have hb_mod : optFace (L_darts[(i.1 + 1) % L_darts.length]'(Nat.mod_lt _ hpos_d)) = some b := by
   simpa[L_opt,hlen_eq] using hb
  by_cases hlt : i.1 + 1 < L_darts.length
  .
   have hmod : (i.1 + 1) % L_darts.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
   have hb' : optFace L_darts[i.1 + 1] = some b := by
    simpa[hmod] using hb_mod
   exact (List.isChain_iff_getElem.mp hchain) i.1 hlt a b ha' hb'
  .
   have heq_last : i.1 + 1 = L_darts.length := by omega
   have hmod : (i.1 + 1) % L_darts.length = 0 := by
    rw[heq_last,Nat.mod_self]
   have hb' : optFace L_darts[0] = some b := by
    simpa[hmod] using hb_mod
   have h1 : L_darts[i.1] = L_darts.getLast hLne := by
    rw[List.getLast_eq_getElem];congr 1;omega
   have h2 : L_darts[0] = L_darts.head hLne := by
    rw[List.head_eq_getElem]
   rw[h1] at ha';rw[h2] at hb'
   exact hwrap a b ha' hb'
 exact (Finset.card_le_card hsub).trans (j9 L_opt hlen hadj_opt)
lemma jR (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr)
  (_hTS : qL (q0 rot v) ≠ true) {a b c : ℕ} (hL : q0 rot v = [a,b,c]) :
  ((zo rot v a b c).card : ℚ) * qW [a,b,c] (qf rot v) <=
   z6 [a,b,c] (qf rot v) := by
 have hdeg_eq : Nat.card (G.neighborSet v) = 3 := by
  rw[← zq rot v,hL];rfl
 have hcard_le1_of_single_tri :
   ∀ (P : qR rot -> Prop),(q0 rot v).count 3 = 1 ->
   ((((qd G v).filter (fun d => _fz rot d = 3)).image (qM rot)).filter P).card <= 1 := by
  intro P hcnt
  obtain ⟨t,_,_,ht⟩ := qm rot v 3 hcnt
  rw[ht,Finset.image_singleton]
  exact (Finset.card_filter_le _ _).trans (by simp)
 have hunit_le := wy (hL ▸ qc) (qf rot v)
 have hunit_nn : 0 <= qW [a,b,c] (qf rot v) := by unfold qW;positivity
 unfold zo
 by_cases h3311 : a = 3 /\ b = 3 /\ (c = 11 \/ c = 12)
 .
  rw[if_pos h3311]
  have hcard1 : ((((qd G v).filter (fun d => _fz rot d = 3)).image (qM rot)).filter
    (fun F => q4 rot F = 11)).card <= 1 := by
   rw[Finset.card_le_one]
   intro F₁ hF₁ F₂ hF₂
   obtain ⟨himg1,hsz1'⟩ := _mF.mp hF₁
   obtain ⟨t₁',ht1'f,ht1'eq⟩ := _mI.mp himg1
   obtain ⟨ht1',hs1'⟩ := _mF.mp ht1'f
   obtain ⟨himg2,hsz2'⟩ := _mF.mp hF₂
   obtain ⟨t₂',ht2'f,ht2'eq⟩ := _mI.mp himg2
   obtain ⟨ht2',hs2'⟩ := _mF.mp ht2'f
   subst ht1'eq;subst ht2'eq
   dsimp only[qM] at hsz1' hsz2'
   by_cases hteq : t₁' = t₂'
   . rw[hteq]
   have hfst : t₂'.fst = t₁'.fst := by
    rw[(q6 v t₁').mp ht1',(q6 v t₂').mp ht2']
   obtain ⟨i,hi,hid⟩ := zR rot q1 hfst
   rw[(q6 v t₁').mp ht1',hdeg_eq] at hi
   rcases (show i = 0 \/ i = 1 \/ i = 2 by omega) with rfl | rfl | rfl
   . simp at hid;exact absurd hid hteq
   .
    simp only[Function.iterate_one] at hid
    have hlast : z8 rot (rot t₁') = _fs rot t₂' := by
     unfold z8;rw[hid,if_neg (by omega)]
    have heq := zB rot q7 q1 qA qv (d := t₁')
     (by omega) (Or.inl (by rw[hid];exact hs2')) (by omega) (by rw[hlast];omega)
    rw[hlast] at heq;exact heq
   .
    have hrot2 : rot t₂' = t₁' := by
     have h3 := zx rot q1 t₁'
     rw[(q6 v t₁').mp ht1',hdeg_eq] at h3
     simpa[← hid,Function.iterate_succ_apply'] using h3
    have hlast : z8 rot (rot t₂') = _fs rot t₁' := by
     unfold z8;rw[hrot2,if_neg (by omega)]
    have heq := zB rot q7 q1 qA qv (d := t₂')
     (by omega) (Or.inl (by rw[hrot2];exact hs1')) (by omega) (by rw[hlast];omega)
    rw[hlast] at heq;exact heq.symm
  have h1Q : ((((((qd G v).filter (fun d => _fz rot d = 3)).image (qM rot)).filter
    (fun F => q4 rot F = 11)).card : ℚ)) <= 1 := by exact_mod_cast hcard1
  nlinarith
 rw[if_neg h3311]
 by_cases h346 : a = 3 /\ b = 4 /\ c = 6
 .
  obtain ⟨rfl,rfl,rfl⟩ := h346
  rw[if_pos ⟨rfl,rfl,rfl⟩]
  obtain ⟨t,_,_,ht_uniq⟩ := qm rot v 3 (by rw[hL];decide)
  obtain ⟨q,_,hq_sz,hq_uniq⟩ := qm rot v 4 (by rw[hL];decide)
  have hsub : ((qd G v).biUnion fun d =>
    if _fz rot d = 3 then {qM rot d}
    else if _fz rot d = 4 then z1 rot d
    else ∅).filter (fun F => q4 rot F = 11) ⊆
    {qM rot t} ∪ (z1 rot q).filter (fun F => q4 rot F = 11) := by
   intro F hF
   obtain ⟨hbi,hF11⟩ := _mF.mp hF
   obtain ⟨d,hd,hFd⟩ := _mB.mp hbi
   split_ifs at hFd with hd3 hd4
   .
    have hdt : d = t := by
     have : d ∈ (qd G v).filter (fun e => _fz rot e = 3) := _mF.mpr ⟨hd,hd3⟩
     rw[ht_uniq] at this;exact _mS.mp this
    subst hdt;simp [_mS.mp hFd]
   .
    have hdq : d = q := by
     have : d ∈ (qd G v).filter (fun e => _fz rot e = 4) := _mF.mpr ⟨hd,hd4⟩
     rw[hq_uniq] at this;exact _mS.mp this
    subst hdq;exact Finset.mem_union_right _ (_mF.mpr ⟨hFd,hF11⟩)
   . simp at hFd
  have hfl_le1 : ((z1 rot q).filter (fun F => q4 rot F = 11)).card <= 1 := by
   rw[Finset.card_le_one];intro F₁ h1 F₂ h2
   simp only[z1,_mF,_mN,_mS] at h1 h2
   rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
   . rfl
   . exact zK rot q1 qA qv hq_sz (by omega) (by omega)
   . exact (zK rot q1 qA qv hq_sz (by omega) (by omega)).symm
   . rfl
  have hcard2 : (((qd G v).biUnion fun d =>
    if _fz rot d = 3 then {qM rot d}
    else if _fz rot d = 4 then z1 rot d
    else ∅).filter (fun F => q4 rot F = 11)).card <= 2 := by
   have hle := Finset.card_le_card hsub
   have hu := Finset.card_union_le ({qM rot t})
    ((z1 rot q).filter (fun F => q4 rot F = 11))
   simp only[Finset.card_singleton] at hu;omega
  have h2Q : (((((qd G v).biUnion fun d =>
    if _fz rot d = 3 then {qM rot d}
    else if _fz rot d = 4 then z1 rot d
    else ∅).filter (fun F => q4 rot F = 11)).card : ℚ)) <= 2 := by exact_mod_cast hcard2
  unfold qW z6 qY z7;dsimp only[qL]
  norm_num;linarith
 rw[if_neg h346]
 by_cases h34 : a = 3 /\ b = 4 /\ 5 <= c /\ c <= 41
 .
  obtain ⟨rfl,rfl,hc5,hc41⟩ := h34
  rw[if_pos ⟨rfl,rfl,hc5,hc41⟩]
  have hcnt3 : (q0 rot v).count 3 = 1 := by
   rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
  have hcnt4 : (q0 rot v).count 4 = 1 := by
   rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
  obtain ⟨t,ht_mem,ht_sz,ht_uniq⟩ := qm rot v 3 hcnt3
  obtain ⟨q,hq_mem,hq_sz,hq_uniq⟩ := qm rot v 4 hcnt4
  have hadj : rot q = t \/ rot t = q := by
   have hfst : q.fst = t.fst := by
    rw[(q6 v t).mp ht_mem,(q6 v q).mp hq_mem]
   obtain ⟨i,hi,hid⟩ := zR rot q1 hfst
   rw[(q6 v t).mp ht_mem,hdeg_eq] at hi
   have hne : t ≠ q := by intro h;rw[h] at ht_sz;omega
   rcases (show i = 0 \/ i = 1 \/ i = 2 by omega) with rfl | rfl | rfl
   . simp at hid;exact absurd hid hne
   . right;simpa using hid
   .
    left
    have h3 := zx rot q1 t
    rw[(q6 v t).mp ht_mem,hdeg_eq] at h3
    simpa[← hid,Function.iterate_succ_apply'] using h3
  have hcard1 : (((qd G v).biUnion fun d =>
    if _fz rot d = 3 then {qM rot d}
    else if _fz rot d = 4 then
     ((qd G v).filter (fun t => _fz rot t = 3)).image (qP rot d)
    else ∅).filter (fun F => q4 rot F = 11)).card <= 1 := by
   rw[Finset.card_le_one];intro F₁ hF₁ F₂ hF₂
   have hmem_pair : ∀ {F},F ∈ ((qd G v).biUnion fun d =>
     if _fz rot d = 3 then {qM rot d}
     else if _fz rot d = 4 then
      ((qd G v).filter (fun t => _fz rot t = 3)).image (qP rot d)
     else ∅).filter (fun F => q4 rot F = 11) ->
     (F = qM rot t \/ F = qP rot q t) /\ q4 rot F = 11 := by
    intro F hF
    obtain ⟨hbi,hsz⟩ := _mF.mp hF
    obtain ⟨d,hd,hFd⟩ := _mB.mp hbi
    refine ⟨?_,hsz⟩
    split_ifs at hFd with hd3 hd4
    .
     have hdt : d = t := by
      have : d ∈ (qd G v).filter (fun e => _fz rot e = 3) := _mF.mpr ⟨hd,hd3⟩
      rw[ht_uniq] at this;exact _mS.mp this
     subst hdt;left;exact _mS.mp hFd
    .
     have hdq : d = q := by
      have : d ∈ (qd G v).filter (fun e => _fz rot e = 4) := _mF.mpr ⟨hd,hd4⟩
      rw[hq_uniq] at this;exact _mS.mp this
     subst hdq;rw[ht_uniq,Finset.image_singleton] at hFd
     right;exact _mS.mp hFd
    . simp at hFd
   obtain ⟨h1,hsz1⟩ := hmem_pair hF₁
   obtain ⟨h2,hsz2⟩ := hmem_pair hF₂
   rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
   . rfl
   . exact zW rot q7 q1 qA qv ht_sz hq_sz hadj (by omega) (by omega)
   . exact (zW rot q7 q1 qA qv ht_sz hq_sz hadj (by omega) (by omega)).symm
   . rfl
  have h1Q : (((((qd G v).biUnion fun d =>
    if _fz rot d = 3 then {qM rot d}
    else if _fz rot d = 4 then
     ((qd G v).filter (fun t => _fz rot t = 3)).image (qP rot d)
    else ∅).filter (fun F => q4 rot F = 11)).card : ℚ)) <= 1 := by exact_mod_cast hcard1
  nlinarith
 rw[if_neg h34]
 by_cases h367 : a = 3 /\ b = 6 /\ c = 7
 .
  obtain ⟨rfl,rfl,rfl⟩ := h367
  rw[if_pos ⟨rfl,rfl,rfl⟩]
  have hcard1 := hcard_le1_of_single_tri (fun F => q4 rot F = 40 \/ q4 rot F = 41)
   (by rw[hL];decide)
  have h1Q : ((({F ∈ Finset.image (qM rot) ({d ∈ qd G v | _fz rot d = 3}) |
    q4 rot F = 40 \/ q4 rot F = 41}).card : ℚ)) <= 1 := by
   have hcard1' : ({F ∈ Finset.image (qM rot) ({d ∈ qd G v | _fz rot d = 3}) |
     q4 rot F = 40 \/ q4 rot F = 41}).card <= 1 := by convert hcard1
   exact_mod_cast hcard1'
  nlinarith
 rw[if_neg h367]
 by_cases h3ab : a = 3 /\ 7 <= b /\ b <= c /\ c <= 10
 .
  obtain ⟨rfl,hb7,hbc,hc10⟩ := h3ab
  rw[if_pos ⟨rfl,hb7,hbc,hc10⟩]
  have hcnt3 : (q0 rot v).count 3 = 1 := by
   rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
  have hcard1 := hcard_le1_of_single_tri
   (fun F => 14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19) hcnt3
  have h1Q : ((({F ∈ Finset.image (qM rot) ({d ∈ qd G v | _fz rot d = 3}) |
    14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19}).card : ℚ)) <= 1 := by
   have hcard1' : ({F ∈ Finset.image (qM rot) ({d ∈ qd G v | _fz rot d = 3}) |
     14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19}).card <= 1 := by convert hcard1
   exact_mod_cast hcard1'
  nlinarith
 rw[if_neg h3ab]
 by_cases h456 : a = 4 /\ b = 5 /\ c = 6
 .
  obtain ⟨rfl,rfl,rfl⟩ := h456
  rw[if_pos ⟨rfl,rfl,rfl⟩]
  obtain ⟨q,_,_,hq⟩ := qm rot v 4 (by rw[hL];decide)
  obtain ⟨h,_,_,hh⟩ := qm rot v 6 (by rw[hL];decide)
  have hcard1 : ((((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
    ((qd G v).filter (fun h => _fz rot h = 6)).image (qP rot q)).filter
    (fun F => q4 rot F = 11)).card <= 1 := by
   rw[hq,hh,Finset.singleton_biUnion,Finset.image_singleton]
   exact (Finset.card_filter_le _ _).trans (by simp)
  have h1Q : ((((((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
    ((qd G v).filter (fun h => _fz rot h = 6)).image (qP rot q)).filter
    (fun F => q4 rot F = 11)).card : ℚ)) <= 1 := by exact_mod_cast hcard1
  nlinarith
 rw[if_neg h456]
 simp only[Finset.card_empty,Nat.cast_zero,zero_mul]
 unfold z6;positivity
lemma jS (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr)
  {a b c d : ℕ} (hL : q0 rot v = [a,b,c,d]) :
  ((zl rot v a b c d).card : ℚ) * qW [a,b,c,d] (qf rot v) <=
   z6 [a,b,c,d] (qf rot v) := by
 have hdeg_eq : Nat.card (G.neighborSet v) = 4 := by
  rw[← zq rot v,hL];rfl
 have hunit_le := wy (hL ▸ qc) (qf rot v)
 have hunit_nn : 0 <= qW [a,b,c,d] (qf rot v) := by unfold qW;positivity
 unfold zl
 by_cases h3335 : a = 3 /\ b = 3 /\ c = 3 /\ d = 5
 .
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h3335
  rw[if_pos ⟨rfl,rfl,rfl,rfl⟩]
  obtain ⟨p,_,_,hp⟩ := qm rot v 5 (by rw[hL];decide)
  have hcard1 : ((((qd G v).filter (fun e => _fz rot e = 5)).image
    (fun e => qM rot (rot (rot e)))).filter
    (fun F => q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41)).card <= 1 := by
   rw[hp,Finset.image_singleton];exact (Finset.card_filter_le _ _).trans (by simp)
  have h1Q : ((({F ∈ Finset.image (fun e => qM rot (rot (rot e))) ({e ∈ qd G v | _fz rot e = 5}) |
    q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41}).card : ℚ)) <= 1 := by
   exact_mod_cast hcard1
  nlinarith
 rw[if_neg h3335]
 by_cases h33311 : a = 3 /\ b = 3 /\ c = 3 /\ (d = 11 \/ d = 12)
 .
  obtain ⟨rfl,rfl,rfl,hd⟩ := h33311
  rw[if_pos ⟨rfl,rfl,rfl,hd⟩]
  have hcntd : (q0 rot v).count d = 1 := by rcases hd with rfl | rfl <;> rw[hL] <;> decide
  obtain ⟨p,hp_mem,hp_sz,hp_uniq⟩ := qm rot v d hcntd
  have hp_fst : p.fst = v := (q6 v p).mp hp_mem
  set τ₁ := rot p;set τ₂ := rot (rot p);set τ₃ := rot (rot (rot p))
  have htris : (qd G v).filter (fun e => _fz rot e = 3) ⊆ {τ₁,τ₂,τ₃} := by
   intro e he
   obtain ⟨he_mem,he_sz⟩ := _mF.mp he
   have hfst : e.fst = p.fst := by rw[(q6 v e).mp he_mem,hp_fst]
   obtain ⟨i,hi,rfl⟩ := zR rot q1 hfst
   rw[hp_fst,hdeg_eq] at hi
   rcases (show i = 0 \/ i = 1 \/ i = 2 \/ i = 3 by omega) with rfl | rfl | rfl | rfl
   . simp at he_sz;omega
   . simp [τ₁]
   . simp [τ₂]
   . simp [τ₃]
  have hmem_tri : ∀ i : ℕ,(i = 1 \/ i = 2) -> _fz rot (rot^[i] p) = 3 := by
   intro i hi
   have hneq : rot^[i] p ≠ p := by
    intro h
    have := zI rot q1 p (i := i) (j := 0)
     (by rw[hp_fst,hdeg_eq];omega) (by rw[hp_fst,hdeg_eq];omega) (by simpa using h)
    omega
   have hmem_v : _fz rot (rot^[i] p) ∈ q0 rot v :=
    (qu rot v _).mpr ⟨rot^[i] p,by rw[w6 rot q1,hp_fst],rfl⟩
   have hne_d : _fz rot (rot^[i] p) ≠ d := by
    intro hdsz
    have h1 : rot^[i] p ∈ (qd G v).filter (fun e => _fz rot e = d) :=
     _mF.mpr ⟨(q6 v _).mpr (by rw[w6 rot q1,hp_fst]),hdsz⟩
    rw[hp_uniq] at h1;exact hneq (_mS.mp h1)
   rw[hL] at hmem_v;simp at hmem_v;omega
  have hsz1 : _fz rot τ₁ = 3 := by simpa[τ₁] using hmem_tri 1 (Or.inl rfl)
  have hsz2 : _fz rot τ₂ = 3 := by simpa[τ₂] using hmem_tri 2 (Or.inr rfl)
  have hsub : (((qd G v).filter (fun e => _fz rot e = 3)).image (qM rot)).filter
    (fun F => q4 rot F = 11) ⊆
    (({qM rot τ₁,qM rot τ₂} : Finset (qR rot)).filter (fun F => q4 rot F = 11)) ∪
    {qM rot τ₃} := by
   intro F hF
   obtain ⟨himg,hF11⟩ := _mF.mp hF
   obtain ⟨e,he,rfl⟩ := _mI.mp himg
   have he3 := htris he
   simp only[_mN,_mS] at he3
   rcases he3 with rfl | rfl | rfl
   . exact Finset.mem_union_left _ (_mF.mpr ⟨by simp,hF11⟩)
   . exact Finset.mem_union_left _ (_mF.mpr ⟨by simp,hF11⟩)
   . exact Finset.mem_union_right _ (by simp)
  have hpair_le1 : (({qM rot τ₁,qM rot τ₂} : Finset (qR rot)).filter
    (fun F => q4 rot F = 11)).card <= 1 := by
   rw[Finset.card_le_one];intro F₁ h1 F₂ h2
   simp only[_mF,_mN,_mS] at h1 h2
   have hlast : z8 rot (rot τ₁) = _fs rot τ₂ := by
    unfold z8;change (if _fz rot τ₂ = 4 then _ else _) = _;rw[if_neg (by omega)]
   rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
   . rfl
   .
    have heq := zB rot q7 q1 qA qv (d := τ₁)
     (by omega) (Or.inl hsz2) (by dsimp [qM] at h1;omega) (by rw[hlast];dsimp [qM] at h2;omega)
    rw[hlast] at heq;exact heq
   .
    have heq := zB rot q7 q1 qA qv (d := τ₁)
     (by omega) (Or.inl hsz2) (by dsimp [qM] at h2;omega) (by rw[hlast];dsimp [qM] at h1;omega)
    rw[hlast] at heq;exact heq.symm
   . rfl
  have hcard2 : ((((qd G v).filter (fun e => _fz rot e = 3)).image (qM rot)).filter
    (fun F => q4 rot F = 11)).card <= 2 := by
   have hle := Finset.card_le_card hsub
   have hu := Finset.card_union_le
    (({qM rot τ₁,qM rot τ₂} : Finset (qR rot)).filter (fun F => q4 rot F = 11))
    {qM rot τ₃}
   simp only[Finset.card_singleton] at hu;omega
  have h2Q : ((((((qd G v).filter (fun e => _fz rot e = 3)).image (qM rot)).filter
    (fun F => q4 rot F = 11)).card : ℚ)) <= 2 := by exact_mod_cast hcard2
  rcases hd with rfl | rfl <;> (
   unfold qW z6 qY z7;dsimp only[qL]
   norm_num;linarith)
 rw[if_neg h33311]
 by_cases h333a : a = 3 /\ b = 3 /\ c = 3 /\ 6 <= d /\ d <= 10
 .
  obtain ⟨rfl,rfl,rfl,hd6,hd10⟩ := h333a
  rw[if_pos ⟨rfl,rfl,rfl,hd6,hd10⟩]
  have hcntd : (q0 rot v).count d = 1 := by
   rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
  obtain ⟨p,_,_,hp⟩ := qm rot v d hcntd
  have hcard1 : ((((qd G v).filter (fun e => _fz rot e = d)).image
    (fun e => qM rot (rot (rot e)))).filter
    (fun F => q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41)).card <= 1 := by
   rw[hp,Finset.image_singleton];exact (Finset.card_filter_le _ _).trans (by simp)
  have h1Q : ((({F ∈ Finset.image (fun e => qM rot (rot (rot e))) ({e ∈ qd G v | _fz rot e = d}) |
    q4 rot F = 11 \/ q4 rot F = 40 \/ q4 rot F = 41}).card : ℚ)) <= 1 := by
   exact_mod_cast hcard1
  nlinarith
 rw[if_neg h333a]
 by_cases h3346 : a = 3 /\ b = 3 /\ c = 4 /\ d = 6
 .
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h3346
  rw[if_pos ⟨rfl,rfl,rfl,rfl⟩]
  obtain ⟨q,_,hq_sz,hq_uniq⟩ := qm rot v 4 (by rw[hL];decide)
  have hfl_le1 : ((z1 rot q).filter (fun F => q4 rot F = 11)).card <= 1 := by
   rw[Finset.card_le_one];intro F₁ h1 F₂ h2
   simp only[z1,_mF,_mN,_mS] at h1 h2
   rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
   . rfl
   . exact zK rot q1 qA qv hq_sz (by omega) (by omega)
   . exact (zK rot q1 qA qv hq_sz (by omega) (by omega)).symm
   . rfl
  have hcard2 : ((((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
    if _fz rot (rot q) = 6 then {qM rot (rot.symm q)} ∪ z1 rot q
    else if _fz rot (rot.symm q) = 6 then {qM rot (rot q)} ∪ z1 rot q
    else ∅).filter (fun F => q4 rot F = 11)).card <= 2 := by
   rw[hq_uniq,Finset.singleton_biUnion]
   split_ifs
   .
    rw[Finset.filter_union]
    have hu := Finset.card_union_le
     (({qM rot (rot.symm q)} : Finset (qR rot)).filter (fun F => q4 rot F = 11))
     ((z1 rot q).filter (fun F => q4 rot F = 11))
    have h1 : (({qM rot (rot.symm q)} : Finset (qR rot)).filter (fun F => q4 rot F = 11)).card <= 1 :=
     (Finset.card_filter_le _ _).trans (by simp)
    omega
   .
    rw[Finset.filter_union]
    have hu := Finset.card_union_le
     (({qM rot (rot q)} : Finset (qR rot)).filter (fun F => q4 rot F = 11))
     ((z1 rot q).filter (fun F => q4 rot F = 11))
    have h1 : (({qM rot (rot q)} : Finset (qR rot)).filter (fun F => q4 rot F = 11)).card <= 1 :=
     (Finset.card_filter_le _ _).trans (by simp)
    omega
   . simp
  have h2Q : ((((((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
    if _fz rot (rot q) = 6 then {qM rot (rot.symm q)} ∪ z1 rot q
    else if _fz rot (rot.symm q) = 6 then {qM rot (rot q)} ∪ z1 rot q
    else ∅).filter (fun F => q4 rot F = 11)).card : ℚ)) <= 2 := by exact_mod_cast hcard2
  have hu : qW [3,3,4,6] (qf rot v) = 1 / 2 := by
   unfold qW qY;dsimp only[qL];norm_num
  have ht : z6 [3,3,4,6] (qf rot v) = 1 := by
   unfold z6 z7;dsimp only[qL];norm_num
  rw[hu,ht];linarith
 rw[if_neg h3346]
 by_cases h33457 : a = 3 /\ b = 3 /\ c = 4 /\ (d = 5 \/ d = 7)
 .
  obtain ⟨rfl,rfl,rfl,hd⟩ := h33457
  rw[if_pos ⟨rfl,rfl,rfl,hd⟩]
  have hcnt4 : (q0 rot v).count 4 = 1 := by rcases hd with rfl | rfl <;> rw[hL] <;> decide
  have hcntd : (q0 rot v).count d = 1 := by rcases hd with rfl | rfl <;> rw[hL] <;> decide
  obtain ⟨q,hq_mem,hq_sz,hq_uniq⟩ := qm rot v 4 hcnt4
  obtain ⟨p,_,_,hp_uniq⟩ := qm rot v d hcntd
  have hq_fst : q.fst = v := (q6 v q).mp hq_mem
  have hrot_ne_q : rot q ≠ q := zj rot q7 q1 q
  have hrots_ne_q : rot.symm q ≠ q := by
   intro h;exact hrot_ne_q (by calc rot q = rot (rot.symm q) := by rw[h]
    _ = q := qs rot q)
  have hrot_ne_rots : rot q ≠ rot.symm q := by
   intro h;apply zL rot q7 q1 (rot.symm q);rw[qs,h]
  have hrot_mem : rot q ∈ qd G v := by rw[q6,qx rot q1,hq_fst]
  have hrots_mem : rot.symm q ∈ qd G v := by
   rw[q6]
   have := qx rot q1 (rot.symm q);rw[qs] at this;rw[← this,hq_fst]
  have htri_of_adj : ∀ {e₁ e₂ : G.Dart},e₁ ∈ qd G v -> e₂ ∈ qd G v ->
    e₁ ≠ q -> e₂ ≠ q -> e₁ ≠ e₂ -> _fz rot e₁ = d -> _fz rot e₂ = 3 := by
   intro e₁ e₂ he1 he2 _ h2q h12 hs1
   have hmem_v : _fz rot e₂ ∈ q0 rot v :=
    (qu rot v _).mpr ⟨e₂,(q6 v e₂).mp he2,rfl⟩
   have hne4 : _fz rot e₂ ≠ 4 := by
    intro h4
    have h1 : e₂ ∈ (qd G v).filter (fun e => _fz rot e = 4) := _mF.mpr ⟨he2,h4⟩
    rw[hq_uniq] at h1;exact h2q (_mS.mp h1)
   have hned : _fz rot e₂ ≠ d := by
    intro hdsz
    have h1 : e₁ ∈ (qd G v).filter (fun e => _fz rot e = d) := _mF.mpr ⟨he1,hs1⟩
    have h2 : e₂ ∈ (qd G v).filter (fun e => _fz rot e = d) := _mF.mpr ⟨he2,hdsz⟩
    rw[hp_uniq] at h1 h2
    exact h12 ((_mS.mp h1).trans (_mS.mp h2).symm)
   rw[hL] at hmem_v;simp at hmem_v;omega
  have hcard1 : ((((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
    if _fz rot (rot q) = d then
     {qM rot (rot.symm q),qP rot q (rot.symm q)}
    else if _fz rot (rot.symm q) = d then
     {qM rot (rot q),qP rot q (rot q)}
    else ∅).filter (fun F => q4 rot F = 11)).card <= 1 := by
   rw[hq_uniq,Finset.singleton_biUnion]
   split_ifs with ha hb
   .
    have ht3 : _fz rot (rot.symm q) = 3 :=
     htri_of_adj hrot_mem hrots_mem hrot_ne_q hrots_ne_q hrot_ne_rots ha
    rw[Finset.card_le_one];intro F₁ h1 F₂ h2
    simp only[_mF,_mN,_mS] at h1 h2
    rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
    . rfl
    .
     exact zW rot q7 q1 qA qv ht3 hq_sz
      (Or.inr (qs rot q)) (by omega) (by omega)
    .
     exact (zW rot q7 q1 qA qv ht3 hq_sz
      (Or.inr (qs rot q)) (by omega) (by omega)).symm
    . rfl
   .
    have ht3 : _fz rot (rot q) = 3 :=
     htri_of_adj hrots_mem hrot_mem hrots_ne_q hrot_ne_q hrot_ne_rots.symm hb
    rw[Finset.card_le_one];intro F₁ h1 F₂ h2
    simp only[_mF,_mN,_mS] at h1 h2
    rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
    . rfl
    .
     exact zW rot q7 q1 qA qv ht3 hq_sz
      (Or.inl rfl) (by omega) (by omega)
    .
     exact (zW rot q7 q1 qA qv ht3 hq_sz
      (Or.inl rfl) (by omega) (by omega)).symm
    . rfl
   . simp
  have h1Q : ((((((qd G v).filter (fun q => _fz rot q = 4)).biUnion fun q =>
    if _fz rot (rot q) = d then
     {qM rot (rot.symm q),qP rot q (rot.symm q)}
    else if _fz rot (rot.symm q) = d then
     {qM rot (rot q),qP rot q (rot q)}
    else ∅).filter (fun F => q4 rot F = 11)).card : ℚ)) <= 1 := by exact_mod_cast hcard1
  nlinarith
 rw[if_neg h33457]
 by_cases h3445 : a = 3 /\ b = 4 /\ c = 4 /\ d = 5
 .
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h3445
  rw[if_pos ⟨rfl,rfl,rfl,rfl⟩]
  obtain ⟨t,_,_,ht⟩ := qm rot v 3 (by rw[hL];decide)
  cases hs : qf rot v
  .
   simp only[Bool.false_eq_true,↓reduceIte,Finset.card_empty,Nat.cast_zero,zero_mul]
   unfold z6;positivity
  .
   have hcard1 : (((qd G v).filter (fun t => _fz rot t = 3)).image (qM rot)).card <= 1 := by
    rw[ht,Finset.image_singleton];simp
   have h1Q : ((((qd G v).filter (fun t => _fz rot t = 3)).image (qM rot)).card : ℚ) <= 1 := by
    exact_mod_cast hcard1
   simp only[↓reduceIte]
   rw[hs] at hunit_le hunit_nn
   nlinarith
 rw[if_neg h3445]
 simp only[Finset.card_empty,Nat.cast_zero,zero_mul]
 unfold z6;positivity
lemma jT (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr)
  {a b c d e : ℕ} (hL : q0 rot v = [a,b,c,d,e]) :
  ((w0 rot v a b c d e).card : ℚ) * qW [a,b,c,d,e] (qf rot v) <=
   z6 [a,b,c,d,e] (qf rot v) := by
 have hdeg_eq : Nat.card (G.neighborSet v) = 5 := by
  rw[← zq rot v,hL];rfl
 have hunit_le := wy (hL ▸ qc) (qf rot v)
 have hunit_nn : 0 <= qW [a,b,c,d,e] (qf rot v) := by unfold qW;positivity
 unfold w0
 by_cases h33335 : a = 3 /\ b = 3 /\ c = 3 /\ d = 3 /\ e = 5
 .
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h33335
  rw[if_pos ⟨rfl,rfl,rfl,rfl,rfl⟩]
  obtain ⟨p,hp_mem,_,hp_uniq⟩ := qm rot v 5 (by rw[hL];decide)
  have hp_fst : p.fst = v := (q6 v p).mp hp_mem
  set τ₂ := rot (rot p);set τ₃ := rot (rot (rot p))
  have hmem_tri : ∀ i : ℕ,(i = 2 \/ i = 3) -> _fz rot (rot^[i] p) = 3 := by
   intro i hi
   have hneq : rot^[i] p ≠ p := by
    intro h
    have := zI rot q1 p (i := i) (j := 0)
     (by rw[hp_fst,hdeg_eq];omega) (by rw[hp_fst,hdeg_eq];omega) (by simpa using h)
    omega
   have hmem_v : _fz rot (rot^[i] p) ∈ q0 rot v :=
    (qu rot v _).mpr ⟨rot^[i] p,by rw[w6 rot q1,hp_fst],rfl⟩
   have hne5 : _fz rot (rot^[i] p) ≠ 5 := by
    intro h5
    have h1 : rot^[i] p ∈ (qd G v).filter (fun e => _fz rot e = 5) :=
     _mF.mpr ⟨(q6 v _).mpr (by rw[w6 rot q1,hp_fst]),h5⟩
    rw[hp_uniq] at h1;exact hneq (_mS.mp h1)
   rw[hL] at hmem_v;simp at hmem_v;omega
  have hsz2 : _fz rot τ₂ = 3 := by simpa[τ₂] using hmem_tri 2 (Or.inl rfl)
  have hsz3 : _fz rot τ₃ = 3 := by simpa[τ₃] using hmem_tri 3 (Or.inr rfl)
  have hcard1 : (((qd G v).filter (fun p => _fz rot p = 5)).biUnion fun p =>
    let f2 := qM rot (rot (rot p))
    let f3 := qM rot (rot (rot (rot p)))
    (if (zp (q0 rot p.snd) && (q4 rot f2 == 11)) ||
      (q4 rot f2 == 40) || (q4 rot f2 == 41) then {f2} else ∅) ∪
    (if (zp (q0 rot (rot.symm p).snd) && (q4 rot f3 == 11)) ||
      (q4 rot f3 == 40) || (q4 rot f3 == 41) then {f3} else ∅)).card <= 1 := by
   rw[hp_uniq,Finset.singleton_biUnion,Finset.card_le_one]
   intro F₁ h1 F₂ h2
   have hmem_info : ∀ {F},
     F ∈ (if (zp (q0 rot p.snd) && (q4 rot (qM rot τ₂) == 11)) ||
        (q4 rot (qM rot τ₂) == 40) || (q4 rot (qM rot τ₂) == 41)
       then ({qM rot τ₂} : Finset (qR rot)) else ∅) ∪
       (if (zp (q0 rot (rot.symm p).snd) && (q4 rot (qM rot τ₃) == 11)) ||
        (q4 rot (qM rot τ₃) == 40) || (q4 rot (qM rot τ₃) == 41)
       then ({qM rot τ₃} : Finset (qR rot)) else ∅) ->
     (F = qM rot τ₂ \/ F = qM rot τ₃) /\ 11 <= q4 rot F := by
    intro F hF
    rcases _mV.mp hF with hL' | hR'
    .
     split_ifs at hL' with hc
     .
      have rfl' := _mS.mp hL';subst rfl'
      simp only[_bO,_bA,_bE] at hc
      exact ⟨Or.inl rfl,by omega⟩
     . simp at hL'
    .
     split_ifs at hR' with hc
     .
      have rfl' := _mS.mp hR';subst rfl'
      simp only[_bO,_bA,_bE] at hc
      exact ⟨Or.inr rfl,by omega⟩
     . simp at hR'
   obtain ⟨h1',hs1⟩ := hmem_info h1
   obtain ⟨h2',hs2⟩ := hmem_info h2
   have hlast : z8 rot (rot τ₂) = _fs rot τ₃ := by
    unfold z8;change (if _fz rot τ₃ = 4 then _ else _) = _;rw[if_neg (by omega)]
   rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
   . rfl
   .
    have heq := zB rot q7 q1 qA qv (d := τ₂)
     (by omega) (Or.inl hsz3) (by dsimp [qM] at hs1;exact hs1)
     (by rw[hlast];dsimp [qM] at hs2;exact hs2)
    rw[hlast] at heq;exact heq
   .
    have heq := zB rot q7 q1 qA qv (d := τ₂)
     (by omega) (Or.inl hsz3) (by dsimp [qM] at hs2;exact hs2)
     (by rw[hlast];dsimp [qM] at hs1;exact hs1)
    rw[hlast] at heq;exact heq.symm
   . rfl
  have h1Q : ((((qd G v).filter (fun p => _fz rot p = 5)).biUnion fun p =>
    let f2 := qM rot (rot (rot p))
    let f3 := qM rot (rot (rot (rot p)))
    (if (zp (q0 rot p.snd) && (q4 rot f2 == 11)) ||
      (q4 rot f2 == 40) || (q4 rot f2 == 41) then ({f2} : Finset (qR rot)) else ∅) ∪
    (if (zp (q0 rot (rot.symm p).snd) && (q4 rot f3 == 11)) ||
      (q4 rot f3 == 40) || (q4 rot f3 == 41) then ({f3} : Finset (qR rot)) else ∅)).card : ℚ) <= 1 := by
   exact_mod_cast hcard1
  nlinarith
 rw[if_neg h33335]
 simp only[Finset.card_empty,Nat.cast_zero,zero_mul]
 unfold z6;positivity
theorem ww (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr) :
  ((qj rot v).card : ℚ) * qW (q0 rot v) (qf rot v) <=
   z6 (q0 rot v) (qf rot v) := by
 by_cases hTS : qL (q0 rot v) = true
 .
  have h3 := yg rot q7 q1 qA qv qc hTS
  have h3Q : ((qj rot v).card : ℚ) <= 3 := by exact_mod_cast h3
  simp only[qW,z6,qY,z7,hTS,↓reduceIte]
  norm_num;linarith
 have hdeg : Nat.card (G.neighborSet v) = (q0 rot v).length := (zq rot v).symm
 have hle5 := yn rot qA qv v
 have hge3 := q7 v
 unfold qj;rw[if_neg hTS]
 cases hL : q0 rot v with
 | nil => rw[hL] at hdeg;simp only[List.length_nil] at hdeg;omega
 | cons a L1 =>
  cases L1 with
  | nil => rw[hL] at hdeg;simp only[List.length_cons,List.length_nil] at hdeg;omega
  | cons b L2 =>
   cases L2 with
   | nil => rw[hL] at hdeg;simp only[List.length_cons,List.length_nil] at hdeg;omega
   | cons c L3 =>
    cases L3 with
    | nil => exact jR rot q7 q1 qA qv qc hTS hL
    | cons d L4 =>
     cases L4 with
     | nil => exact jS rot q7 q1 qA qv qc hL
     | cons e L5 =>
      cases L5 with
      | nil => exact jT rot q7 q1 qA qv qc hL
      | cons _ _ => rw[hL] at hdeg;simp only[List.length_cons] at hdeg;omega
lemma wm (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr) (F : qR rot) :
  z9 rot v (.face F) =
   if F ∈ qj rot v then qW (q0 rot v) (qf rot v) else 0 := by
 unfold z9
 rw[if_pos (ww rot q7 q1 qA qv qc)]
lemma wk (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {v : Fin n} (qc : q0 rot v ∈ qr) :
  z9 rot v .ddface =
   z6 (q0 rot v) (qf rot v) -
    ((qj rot v).card : ℚ) * qW (q0 rot v) (qf rot v) := by
 unfold z9
 rw[if_pos (ww rot q7 q1 qA qv qc)]
lemma ql (rot : _P G) (v : Fin n)
  (qc : q0 rot v ∈ qr) {wNum wDen bNum bDen : ℤ}
  (hwDen : 0 < wDen) (hbDen : 0 < bDen)
  (h : qp (q0 rot v) wNum wDen bNum bDen = true) :
  (bNum : ℚ) / (bDen : ℚ) <= ((wNum : ℚ) / (wDen : ℚ)) * cv rot v := by
 have hp := qE wq qc
 simp only[_bA,decide_eq_true_eq,List.all_eq_true] at hp
 have hlen : (q0 rot v).length = 3 \/ (q0 rot v).length = 4 \/ (q0 rot v).length = 5 := hp.1.1
 have hpos_k : ∀ k ∈ q0 rot v,0 < k := fun k hk => by have := hp.1.2 k hk;omega
 unfold cv
 rw[zD]
 exact yJ (q0 rot v) hlen hpos_k hwDen hbDen h
lemma qz (rot : _P G) (d : G.Dart) :
  rot.symm (_fs rot d) = d.symm :=
 qD rot d.symm
lemma q8 (rot : _P G) (d : G.Dart) :
  _fz rot (rot.symm (_fs rot d)) = _fz rot (rot d) := by
 rw[qz,qh]
lemma zh (rot : _P G) (d : G.Dart) :
  ((_fs rot).symm d).symm = rot.symm d := by
 have h1 : rot ((_fs rot).symm d).symm = d := qs (_fs rot) d
 calc
  ((_fs rot).symm d).symm
   = rot.symm (rot ((_fs rot).symm d).symm) := (qD rot _).symm
  _ = rot.symm d := congrArg rot.symm h1
lemma qw (rot : _P G) (d : G.Dart) :
  _fz rot (rot ((_fs rot).symm d)) = _fz rot (rot.symm d) := by
 rw[qh,zh]
lemma ja (rot : _P G) (d : G.Dart) :
  ((_fs rot).symm d).fst = (rot.symm d).snd := by
 have h := congrArg (fun x : G.Dart => x.snd) (zh rot d)
 simpa using h
lemma qg (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  (rot.symm d).fst = d.fst := by
 have := qx rot q1 (rot.symm d)
 rw[qs] at this;exact this.symm
lemma zy (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot) (d : G.Dart) :
  rot d ≠ rot.symm d := by
 intro h;apply zL rot q7 q1 (rot.symm d)
 rw[qs,h]
lemma z2 (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot) (d : G.Dart) :
  rot.symm d ≠ d := by
 intro h;apply zj rot q7 q1 d
 calc
  rot d = rot (rot.symm d) := by rw[h]
  _ = d := qs rot d
lemma zz (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  _fz rot (rot d) ∈ q0 rot d.fst :=
 (qu rot d.fst _).mpr ⟨rot d,qx rot q1 d,rfl⟩
lemma z3 (rot : _P G)
  (q1 : _HR rot) (d : G.Dart) :
  _fz rot (rot.symm d) ∈ q0 rot d.fst :=
 (qu rot d.fst _).mpr ⟨rot.symm d,qg rot q1 d,rfl⟩
lemma qt (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot) (d : G.Dart) {k : ℕ}
  (h1 : _fz rot (rot d) = k) (h2 : _fz rot (rot.symm d) = k) :
  2 <= (q0 rot d.fst).count k := by
 rw[ws]
 have hsub : ({rot d,rot.symm d} : Finset G.Dart) ⊆
   (qd G d.fst).filter (fun e => _fz rot e = k) := by
  intro e he
  simp only[_mN,_mS] at he
  rcases he with rfl | rfl
  . exact _mF.mpr ⟨(q6 _ _).mpr (qx rot q1 d),h1⟩
  . exact _mF.mpr ⟨(q6 _ _).mpr (qg rot q1 d),h2⟩
 have hcard : ({rot d,rot.symm d} : Finset G.Dart).card = 2 :=
  Finset.card_pair (zy rot q7 q1 d)
 linarith [Finset.card_le_card hsub]
lemma wn {x y a b : ℕ} (h : [x,y].Perm [a,b]) :
  (x = a /\ y = b) \/ (x = b /\ y = a) := by
 have hx : x ∈ [a,b] := h.subset (by simp)
 simp only[_lC,_lN,or_false] at hx
 rcases hx with rfl | rfl
 .
  left;refine ⟨rfl,?_⟩
  have h1 : [y].Perm [b] := (List.perm_cons x).mp h
  simpa using h1.subset (by simp : y ∈ [y])
 .
  right;refine ⟨rfl,?_⟩
  have h1 : [x,y].Perm [x,a] := h.trans (List.Perm.swap x a [])
  have h2 : [y].Perm [a] := (List.perm_cons x).mp h1
  simpa using h2.subset (by simp : y ∈ [y])
lemma jm {x y z a b c : ℕ} (h : [x,y,z].Perm [a,b,c]) :
  (x = a /\ ((y = b /\ z = c) \/ (y = c /\ z = b))) \/
  (x = b /\ ((y = a /\ z = c) \/ (y = c /\ z = a))) \/
  (x = c /\ ((y = a /\ z = b) \/ (y = b /\ z = a))) := by
 have hx : x ∈ [a,b,c] := h.subset (by simp)
 simp only[_lC,_lN,or_false] at hx
 rcases hx with rfl | rfl | rfl
 . left;exact ⟨rfl,wn ((List.perm_cons x).mp h)⟩
 .
  right;left
  have h1 : [x,y,z].Perm [x,a,c] := h.trans (List.Perm.swap x a [c])
  exact ⟨rfl,wn ((List.perm_cons x).mp h1)⟩
 .
  right;right
  have h1 : [a,b,x].Perm [x,a,b] :=
   (List.Perm.cons a (List.Perm.swap x b [])).trans (List.Perm.swap x a [b])
  exact ⟨rfl,wn ((List.perm_cons x).mp (h.trans h1))⟩
lemma qe (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {d : G.Dart} {a b c : ℕ} (hL : q0 rot d.fst = [a,b,c]) :
  (_fz rot d = a /\ ((_fz rot (rot d) = b /\ _fz rot (rot.symm d) = c) \/
   (_fz rot (rot d) = c /\ _fz rot (rot.symm d) = b))) \/
  (_fz rot d = b /\ ((_fz rot (rot d) = a /\ _fz rot (rot.symm d) = c) \/
   (_fz rot (rot d) = c /\ _fz rot (rot.symm d) = a))) \/
  (_fz rot d = c /\ ((_fz rot (rot d) = a /\ _fz rot (rot.symm d) = b) \/
   (_fz rot (rot d) = b /\ _fz rot (rot.symm d) = a))) := by
 have hdeg : (qd G d.fst).card = 3 := by
  rw[wu,← zq rot d.fst,hL];rfl
 have hsub : ({d,rot d,rot.symm d} : Finset G.Dart) ⊆ qd G d.fst := by
  intro e he;simp only[_mN,_mS] at he
  rcases he with rfl | rfl | rfl
  . exact (q6 _ _).mpr rfl
  . exact (q6 _ _).mpr (qx rot q1 d)
  . exact (q6 _ _).mpr (qg rot q1 d)
 have hne1 : d ≠ rot d := (zj rot q7 q1 d).symm
 have hne2 : d ≠ rot.symm d := (z2 rot q7 q1 d).symm
 have hne3 : rot d ≠ rot.symm d := zy rot q7 q1 d
 have hcard3 : ({d,rot d,rot.symm d} : Finset G.Dart).card = 3 := by
  rw[Finset.card_insert_of_notMem (by simp [hne1,hne2]),Finset.card_pair hne3]
 have heq : qd G d.fst = {d,rot d,rot.symm d} :=
  (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
 have hms : (qd G d.fst).val.map (_fz rot) =
   ({_fz rot d,_fz rot (rot d),_fz rot (rot.symm d)} : Multiset ℕ) := by
  rw[heq];simp [hne1,hne2,hne3]
 have hms2 : (qd G d.fst).val.map (_fz rot) = ([a,b,c] : Multiset ℕ) := by
  have hsort : (((qd G d.fst).val.map (_fz rot)).sort (· <= ·) : Multiset ℕ) =
    (qd G d.fst).val.map (_fz rot) := Multiset.sort_eq _ _
  change ((q0 rot d.fst : Multiset ℕ)) = _ at hsort
  rw[hL] at hsort;exact hsort.symm
 have hperm : [_fz rot d,_fz rot (rot d),_fz rot (rot.symm d)].Perm [a,b,c] := by
  rw[← Multiset.coe_eq_coe]
  have hcoe : (([_fz rot d,_fz rot (rot d),_fz rot (rot.symm d)] : List ℕ) : Multiset ℕ) =
    ({_fz rot d,_fz rot (rot d),_fz rot (rot.symm d)} : Multiset ℕ) := rfl
  rw[hcoe,← hms,hms2]
 exact jm hperm
lemma zH (rot : _P G) (F : qR rot) :
  (q2 rot F).card = q4 rot F := by
 induction F using Quot.ind with
 | _ d₀ =>
  change (q2 rot (qy rot d₀)).card = _fz rot d₀
  rw[j6 rot d₀]
  unfold q2
  congr 1;ext d;simp
lemma wT (rot : _P G) (d : G.Dart) :
  qy rot ((_fs rot).symm d) = qy rot d := by
 have h := zX rot ((_fs rot).symm d)
 rw[qs] at h;exact h.symm
lemma q9 (rot : _P G) (F : qR rot) {d : G.Dart}
  (hd : d ∈ q2 rot F) : _fs rot d ∈ q2 rot F := by
 rw[q3] at hd ⊢
 rw[zX,hd]
lemma qn (rot : _P G) (F : qR rot) {d : G.Dart}
  (hd : d ∈ q2 rot F) : (_fs rot).symm d ∈ q2 rot F := by
 rw[q3] at hd ⊢
 rw[wT,hd]
lemma qB (rot : _P G) (d₀ : G.Dart) {i j : ℕ}
  (hi : i < _fz rot d₀) (hj : j < _fz rot d₀)
  (heq : (_fs rot)^[i] d₀ = (_fs rot)^[j] d₀) : i = j := by
 rw[we] at hi hj
 exact (Function.iterate_injOn_Iio_minimalPeriod (f := _fs rot) (x := d₀))
  hi hj heq
lemma zi (rot : _P G) (F : qR rot) (P : ℕ -> Prop)
  [DecidablePred (fun d => P (_fz rot (rot d)) \/ P (_fz rot (rot.symm d)))]
  (hdisj : ∀ d ∈ q2 rot F,¬(P (_fz rot (rot d)) /\ P (_fz rot (rot.symm d)))) :
  ((q2 rot F).filter (fun d => P (_fz rot (rot d)) \/ P (_fz rot (rot.symm d)))).card =
   2 * ((q2 rot F).filter (fun d => P (_fz rot (rot d)))).card := by
 set L := (q2 rot F).filter (fun d => P (_fz rot (rot d)))
 set V := (q2 rot F).filter (fun d => P (_fz rot (rot d)) \/ P (_fz rot (rot.symm d)))
 have himg_eq : L.image (_fs rot) =
   (q2 rot F).filter (fun d => P (_fz rot (rot.symm d))) := by
  ext d;simp only[_mI,_mF,L]
  constructor
  .
   rintro ⟨e,⟨heF,heP⟩,rfl⟩
   refine ⟨q9 rot F heF,?_⟩
   rwa[q8]
  .
   rintro ⟨hdF,hdP⟩
   refine ⟨(_fs rot).symm d,⟨qn rot F hdF,?_⟩,
    qs (_fs rot) d⟩
   rwa[qw]
 have hV_eq : V = L ∪ L.image (_fs rot) := by
  rw[himg_eq];ext d;simp [V,L,and_or_left]
 have hdisj_sets : Disjoint L (L.image (_fs rot)) := by
  rw[himg_eq,Finset.disjoint_left]
  intro d hd1 hd2
  obtain ⟨hdF,h1⟩ := _mF.mp hd1
  obtain ⟨_,h2⟩ := _mF.mp hd2
  exact hdisj d hdF ⟨h1,h2⟩
 rw[hV_eq,Finset.card_union_of_disjoint hdisj_sets,
  Finset.card_image_of_injective L (_fs rot).injective]
 omega
lemma wx (rot : _P G) (F : qR rot)
  {S : Finset G.Dart} (hsub : S ⊆ q2 rot F)
  (hne : S.Nonempty) (hle : S.card + 2 <= q4 rot F) :
  ∃ u ∈ q2 rot F \ S,∃ w ∈ q2 rot F \ S,
   u ≠ w /\ _fs rot u ∈ S /\ (_fs rot).symm w ∈ S := by
 obtain ⟨d₀,hd₀S⟩ := hne
 have hd₀F : d₀ ∈ q2 rot F := hsub hd₀S
 have hN : _fz rot d₀ = q4 rot F := by
  rw[← qa,(q3 rot F d₀).mp hd₀F]
 have hNpos : 0 < _fz rot d₀ := yd rot d₀
 have hex_start : ∃ d ∈ S,(_fs rot).symm d ∉ S := by
  by_contra hno
  push Not at hno
  have himg_sub : S.image (⇑(_fs rot).symm) ⊆ S := by
   intro x hx;obtain ⟨y,hy,rfl⟩ := _mI.mp hx;exact hno y hy
  have himg_eq : S.image (⇑(_fs rot).symm) = S :=
   Finset.eq_of_subset_of_card_le himg_sub
    (by rw[Finset.card_image_of_injective S (_fs rot).symm.injective])
  have hfwd : ∀ d ∈ S,_fs rot d ∈ S := by
   intro d hd
   have : d ∈ S.image (⇑(_fs rot).symm) := by rw[himg_eq];exact hd
   obtain ⟨y,hy,hyEq⟩ := _mI.mp this
   have : _fs rot d = y := by rw[← hyEq,qs]
   rw[this];exact hy
  have hall : ∀ k : ℕ,(_fs rot)^[k] d₀ ∈ S := by
   intro k;induction k with
   | zero => simpa using hd₀S
   | succ k ih => simpa[Function.iterate_succ_apply'] using hfwd _ ih
  have hinj : Set.InjOn (fun k => (_fs rot)^[k] d₀) (Finset.range (_fz rot d₀)) :=
   fun i hi j hj hij => qB rot d₀ (_mR.mp hi) (_mR.mp hj) hij
  have hsub_all : (Finset.range (_fz rot d₀)).image (fun k => (_fs rot)^[k] d₀) ⊆ S := by
   intro x hx;obtain ⟨k,_,rfl⟩ := _mI.mp hx;exact hall k
  have hcard := Finset.card_le_card hsub_all
  rw[Finset.card_image_of_injOn hinj,Finset.card_range] at hcard
  omega
 obtain ⟨d,hdS,hprev⟩ := hex_start
 have hdF : d ∈ q2 rot F := hsub hdS
 have hNd : _fz rot d = q4 rot F := by
  rw[← qa,(q3 rot F d).mp hdF]
 have hex_exit : ∃ r : ℕ,1 <= r /\ r <= S.card /\ (_fs rot)^[r] d ∉ S := by
  by_contra hno
  push Not at hno
  have hsub_run : (Finset.range (S.card + 1)).image (fun k => (_fs rot)^[k] d) ⊆ S := by
   intro x hx
   obtain ⟨k,hk,rfl⟩ := _mI.mp hx
   have hk' : k < S.card + 1 := _mR.mp hk
   rcases eq_or_ne k 0 with rfl | hk0
   . simpa using hdS
   . exact hno k (by omega) (by omega)
  have hinj : Set.InjOn (fun k => (_fs rot)^[k] d) (Finset.range (S.card + 1)) := by
   intro i hi j hj hij
   exact qB rot d
    (by have := _mR.mp hi;omega) (by have := _mR.mp hj;omega) hij
  have hcard := Finset.card_le_card hsub_run
  rw[Finset.card_image_of_injOn hinj,Finset.card_range] at hcard
  omega
 let P : ℕ -> Prop := fun r => 1 <= r /\ (_fs rot)^[r] d ∉ S
 have hexP : ∃ r,P r := by obtain ⟨r,h1,_,h3⟩ := hex_exit;exact ⟨r,h1,h3⟩
 let r := Nat.find hexP
 have hr_spec : 1 <= r /\ (_fs rot)^[r] d ∉ S := Nat.find_spec hexP
 have hr_le : r <= S.card := by
  obtain ⟨r0,h1,h2,h3⟩ := hex_exit
  exact (Nat.find_min' hexP ⟨h1,h3⟩).trans h2
 have hr_prev : (_fs rot)^[r - 1] d ∈ S := by
  by_cases hr1 : r = 1
  . simpa[hr1] using hdS
  .
   have hlt : r - 1 < r := by omega
   have hnotP := Nat.find_min hexP hlt
   by_contra hnot
   exact hnotP ⟨by omega,hnot⟩
 set u := (_fs rot).symm d
 set w := (_fs rot)^[r] d
 have huF : u ∈ q2 rot F := qn rot F hdF
 have hwF : w ∈ q2 rot F := by
  rw[q3,zg,(q3 rot F d).mp hdF]
 have hu_eq : u = (_fs rot)^[_fz rot d - 1] d := by
  have hcyc := qq rot d
  have qv : 0 < _fz rot d := yd rot d
  have h1 : _fz rot d = (_fz rot d - 1) + 1 := by omega
  rw[h1,Function.iterate_succ_apply'] at hcyc
  have h2 : (_fs rot).symm (_fs rot ((_fs rot)^[_fz rot d - 1] d)) =
    (_fs rot).symm d := congrArg (⇑(_fs rot).symm) hcyc
  rw[qD] at h2
  exact h2.symm
 have huw : u ≠ w := by
  intro heq
  rw[hu_eq] at heq
  have := qB rot d (by omega) (by omega) heq
  omega
 have hfw : (_fs rot).symm w ∈ S := by
  have h1 : r = (r - 1) + 1 := by omega
  have hw_eq : w = _fs rot ((_fs rot)^[r - 1] d) := by
   dsimp only[w];conv_lhs => rw[h1];rw[Function.iterate_succ_apply']
  rw[hw_eq,qD]
  exact hr_prev
 exact ⟨u,Finset.mem_sdiff.mpr ⟨huF,hprev⟩,w,Finset.mem_sdiff.mpr ⟨hwF,hr_spec.2⟩,
  huw,by simpa[u] using hdS,hfw⟩
lemma jv (rot : _P G) (v : Fin n) {F : qR rot}
  (hF : F ∈ qj rot v) :
  q4 rot F = 11 \/ (14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19) := by
 unfold qj at hF
 dsimp only at hF
 split_ifs at hF with hTS
 . have hsz := (_mF.mp hF).2;omega
 .
  cases hL : q0 rot v with
  | nil => simp [hL] at hF
  | cons a L1 =>
   cases L1 with
   | nil => simp [hL] at hF
   | cons b L2 =>
    cases L2 with
    | nil => simp [hL] at hF
    | cons c L3 =>
     cases L3 with
     | nil =>
      rw[hL] at hF;dsimp only at hF
      unfold zo at hF
      split_ifs at hF <;> (try exact absurd hF (Finset.notMem_empty _)) <;>
       (have hsz := (_mF.mp hF).2;omega)
     | cons d L4 =>
      cases L4 with
      | nil =>
       rw[hL] at hF;dsimp only at hF
       unfold zl at hF
       split_ifs at hF with h1 h2 h3 h4 h5 h6 h7
       . have hsz := (_mF.mp hF).2;omega
       . have hsz := (_mF.mp hF).2;omega
       . have hsz := (_mF.mp hF).2;omega
       . have hsz := (_mF.mp hF).2;omega
       . have hsz := (_mF.mp hF).2;omega
       ·
        have hsp : q0 rot v = [3,4,4,5] /\
          ∃ t p : G.Dart,t ∈ qd G v /\ p ∈ qd G v /\
           _fz rot t = 3 /\ _fz rot p = 5 /\ rot (rot t) = p /\
           q4 rot (qM rot t) = 11 /\
           zb (q0 rot p.snd) = false /\
           zb (q0 rot (rot.symm p).snd) = false := of_decide_eq_true h7
        obtain ⟨hL',t₀,_,ht0m,_,ht03,_,_,ht011,_,_⟩ := hsp
        obtain ⟨t,htF,rfl⟩ := _mI.mp hF
        obtain ⟨t₁,_,_,ht1u⟩ := qm rot v 3 (by rw[hL'];decide)
        have hteq : t = t₀ := by
         have h1' : t ∈ (qd G v).filter (fun e => _fz rot e = 3) := htF
         have h2' : t₀ ∈ (qd G v).filter (fun e => _fz rot e = 3) :=
          _mF.mpr ⟨ht0m,ht03⟩
         rw[ht1u] at h1' h2'
         exact (_mS.mp h1').trans (_mS.mp h2').symm
        rw[hteq,ht011];left;rfl
       . simp at hF
       . simp at hF
      | cons e L5 =>
       cases L5 with
       | nil =>
        rw[hL] at hF;dsimp only at hF
        unfold w0 at hF
        split_ifs at hF
        .
         obtain ⟨p,_,hFp⟩ := _mB.mp hF
         rcases _mV.mp hFp with hL' | hR'
         .
          split_ifs at hL' with hc
          .
           rw[_mS.mp hL']
           simp only[_bO,_bA,_bE] at hc;omega
          . simp at hL'
         .
          split_ifs at hR' with hc
          .
           rw[_mS.mp hR']
           simp only[_bO,_bA,_bE] at hc;omega
          . simp at hR'
        . simp at hF
       | cons _ _ => rw[hL] at hF;simp at hF
lemma zC (rot : _P G) (v : Fin n) {F : qR rot}
  (hsz : q4 rot F ≠ 11 /\ ¬(14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19)) :
  z9 rot v (.face F) = 0 := by
 unfold z9
 split_ifs with h1
 .
  dsimp only
  split_ifs with h2
  . exfalso;have := jv rot v h2;omega
  . rfl
 . rfl
lemma jo (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) :
  0 <= qO rot .ddface /\
  ((∃ v : Fin n,z5 rot v .ddface ≠ 0) -> (6 : ℚ) / 10000 <= qO rot .ddface) /\
  ((∃ v : Fin n,z5 rot v .ddface ≠ 0 /\ 5 ∈ q0 rot v /\ q0 rot v ≠ [5,5,9]) ->
   (15 : ℚ) / 1000 <= qO rot .ddface) := by
 have hterm : ∀ v : Fin n,
   0 <= cv rot v * z5 rot v .ddface /\
   (z5 rot v .ddface ≠ 0 -> (6 : ℚ) / 10000 <= cv rot v * z5 rot v .ddface) /\
   (z5 rot v .ddface ≠ 0 -> 5 ∈ q0 rot v -> q0 rot v ≠ [5,5,9] ->
    (15 : ℚ) / 1000 <= cv rot v * z5 rot v .ddface) := by
  intro v
  set L := q0 rot v
  set s := qf rot v
  have hv : L ∈ qr := qc v
  have hp_eq : z5 rot v .ddface =
    ((zr L : ℚ) + (z7 L s : ℚ) -
     ((qj rot v).card : ℚ) * (qY L s : ℚ)) / 84 := by
   unfold z5 zQ
   rw[wk rot q7 q1 qA qv hv]
   unfold wi z6 qW
   ring
  have hnn : 0 <= z5 rot v .ddface := yo rot v .ddface
  by_cases hsum0 : zr L + z7 L s = 0
  .
   have hp0 : z5 rot v .ddface = 0 := by
    have h1 : zr L = 0 := by omega
    have h2 : z7 L s = 0 := by omega
    have hle : ((qj rot v).card : ℚ) * qW L s <= z6 L s :=
     ww rot q7 q1 qA qv hv
    have hnn2 : 0 <= ((qj rot v).card : ℚ) * qW L s := by unfold qW;positivity
    have hle0 : ((qj rot v).card : ℚ) * (qY L s : ℚ) / 84 <= 0 := by
     unfold qW z6 at hle;rw[h2] at hle;norm_num at hle;linarith
    have hnn0 : 0 <= ((qj rot v).card : ℚ) * (qY L s : ℚ) / 84 := by
     unfold qW at hnn2;linarith
    rw[hp_eq,h1,h2];push_cast;linarith
   refine ⟨by rw[hp0];simp,fun h => absurd hp0 h,fun h _ _ => absurd hp0 h⟩
  .
   have hdd := qE jj hv
   simp only[List.all_cons,List.all_nil,Bool.and_true,_bA] at hdd
   have hdds : (if zr L + z7 L s == 0 then true
     else qp L 1 1 0 1 &&
      qp L (zG L s : ℤ) 84 6 10000 &&
      (!(5 ∈ L && L != [5,5,9]) || qp L (zG L s : ℤ) 84 15 1000)) = true := by
    cases hs : s <;> simp_all
   have hne0 : (zr L + z7 L s == 0) = false := by
    rw[beq_eq_false_iff_ne];exact hsum0
   rw[hne0] at hdds
   simp only[Bool.false_eq_true,↓reduceIte,_bA] at hdds
   have hcv0 : (0 : ℚ) <= cv rot v := by
    have := ql rot v hv (by omega) (by omega) hdds.1.1
    simpa using this
   have hmin_ge : z5 rot v .ddface ≠ 0 -> ((zG L s : ℚ) / 84) <= z5 rot v .ddface := by
    intro hpne
    have hppos : 0 < z5 rot v .ddface := lt_of_le_of_ne hnn hpne.symm
    unfold zG
    split_ifs with hd1
    .
     have h2nn : 0 <= z9 rot v .ddface := wv rot v .ddface
     unfold z5 zQ wi at *
     linarith
    .
     have hd0 : zr L = 0 := by omega
     have hdvd := qE jz hv
     simp only[List.all_cons,List.all_nil,Bool.and_true,_bA,decide_eq_true_eq] at hdvd
     have hdvd_s : z7 L s = 0 \/ (0 < qY L s /\ z7 L s % qY L s = 0) := by
      cases hs : s <;> simp_all
     have htpos : z7 L s ≠ 0 := by omega
     obtain ⟨hupos,hmod⟩ := hdvd_s.resolve_left htpos
     obtain ⟨q,hq⟩ : ∃ q,z7 L s = qY L s * q :=
      ⟨z7 L s / qY L s,(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
     rw[hp_eq,hd0,Nat.cast_zero,zero_add,hq,Nat.cast_mul] at hppos ⊢
     have hqgt : (qj rot v).card < q := by
      by_contra hle
      have hleQ : (q : ℚ) <= ((qj rot v).card : ℚ) := by exact_mod_cast (show q <= _ by omega)
      have huQ : (0 : ℚ) < (qY L s : ℚ) := by exact_mod_cast hupos
      nlinarith
     have hdiff : ((qj rot v).card : ℚ) + 1 <= (q : ℚ) := by exact_mod_cast (show _ + 1 <= q by omega)
     have huQ : (0 : ℚ) <= (qY L s : ℚ) := by positivity
     nlinarith
   refine ⟨mul_nonneg hcv0 hnn,?_,?_⟩
   .
    intro hpne
    have hb1 := ql rot v hv (by omega) (by omega) hdds.1.2
    have hle := hmin_ge hpne
    have hb1' : (6 : ℚ) / 10000 <= ((zG L s : ℚ) / 84) * cv rot v := by
     norm_num at hb1 ⊢;exact hb1
    calc
     (6 : ℚ) / 10000 <= ((zG L s : ℚ) / 84) * cv rot v := hb1'
     _ = cv rot v * ((zG L s : ℚ) / 84) := mul_comm _ _
     _ <= cv rot v * z5 rot v .ddface := mul_le_mul_of_nonneg_left hle hcv0
   .
    intro hpne h5 hne559
    have hcond : (5 ∈ L && L != [5,5,9]) = true := by
     simp [h5,hne559]
    have hb2_bool : qp L (zG L s : ℤ) 84 15 1000 = true := by
     simpa[hcond] using hdds.2
    have hb2 := ql rot v hv (by omega) (by omega) hb2_bool
    have hle := hmin_ge hpne
    have hb2' : (15 : ℚ) / 1000 <= ((zG L s : ℚ) / 84) * cv rot v := by
     norm_num at hb2 ⊢;exact hb2
    calc
     (15 : ℚ) / 1000 <= ((zG L s : ℚ) / 84) * cv rot v := hb2'
     _ = cv rot v * ((zG L s : ℚ) / 84) := mul_comm _ _
     _ <= cv rot v * z5 rot v .ddface := mul_le_mul_of_nonneg_left hle hcv0
 refine ⟨Finset.sum_nonneg (fun v _ => (hterm v).1),?_,?_⟩
 .
  rintro ⟨v,hv⟩
  calc
   (6 : ℚ) / 10000 <= cv rot v * z5 rot v .ddface := (hterm v).2.1 hv
   _ <= ∑ w : Fin n,cv rot w * z5 rot w .ddface :=
    Finset.single_le_sum (fun w _ => (hterm w).1) (_mU v)
 .
  rintro ⟨v,hv,h5,hne⟩
  calc
   (15 : ℚ) / 1000 <= cv rot v * z5 rot v .ddface := (hterm v).2.2 hv h5 hne
   _ <= ∑ w : Fin n,cv rot w * z5 rot w .ddface :=
    Finset.single_le_sum (fun w _ => (hterm w).1) (_mU v)
lemma wA (rot : _P G)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qv : _HP rot)
  (qc : _HA rot) :
  let Zset := Finset.univ.filter (fun v : Fin n => qT (q0 rot v) = true)
  Zset.card <= 210 /\
  qO rot .dface = -(2 * (Zset.card : ℚ)) / (210 * 209) /\
  -(2 : ℚ) / 209 <= qO rot .dface := by
 intro Zset
 have hcurv_Z : ∀ v ∈ Zset,curvature rot v = 2 / 210 := by
  intro v hv
  have hdf : qT (q0 rot v) = true := (_mF.mp hv).2
  have h1 := qE yj (qc v)
  have h2 : zV (q0 rot v) * 210 = 2 * zt (q0 rot v) := by
   simpa[hdf] using h1
  have hp := qE wq (qc v)
  simp only[_bA,decide_eq_true_eq,List.all_eq_true] at hp
  have hpos_k : ∀ k ∈ q0 rot v,0 < k := fun k hk => by have := hp.1.2 k hk;omega
  have hden_pos : (0 : ℤ) < zt (q0 rot v) := jq _ hp.1.1 hpos_k
  have hdenQ : (zt (q0 rot v) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  rw[zD,wI _ hp.1.1 hpos_k]
  have h2Q : (zV (q0 rot v) : ℚ) * 210 = 2 * (zt (q0 rot v) : ℚ) := by exact_mod_cast h2
  field_simp;linarith
 have hZ_le : Zset.card <= 210 := by
  have hsum_le : ∑ v ∈ Zset,curvature rot v <= ∑ v : Fin n,curvature rot v :=
   Finset.sum_le_univ_sum_of_nonneg (fun v => le_of_lt (qv v))
  rw[ji rot zE] at hsum_le
  have hsum_eq : ∑ v ∈ Zset,curvature rot v = (Zset.card : ℚ) * (2 / 210) := by
   rw[Finset.sum_congr rfl (fun v hv => hcurv_Z v hv),Finset.sum_const,nsmul_eq_mul]
  rw[hsum_eq] at hsum_le
  have : (Zset.card : ℚ) <= 210 := by linarith
  exact_mod_cast this
 have hcf : qO rot .dface = -(2 * (Zset.card : ℚ)) / (210 * 209) := by
  unfold qO
  have hpair_df : ∀ v : Fin n,z5 rot v .dface = if qT (q0 rot v) = true then 1 else 0 := by
   intro v
   have hp2 : z9 rot v .dface = 0 := by unfold z9;split_ifs <;> rfl
   unfold z5 zQ wO j4
   rw[hp2,add_zero]
   split_ifs <;> norm_num
  simp_rw[hpair_df,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  have heq : ∑ v ∈ Zset,cv rot v = ∑ v ∈ Zset,(-(2 : ℚ) / (210 * 209)) := by
   refine Finset.sum_congr rfl fun v hv => ?_
   unfold cv;rw[hcurv_Z v hv];norm_num
  rw[heq,Finset.sum_const,nsmul_eq_mul];ring
 have hZ_Q : (Zset.card : ℚ) <= 210 := by exact_mod_cast hZ_le
 refine ⟨hZ_le,hcf,?_⟩
 rw[hcf];linarith
lemma jC (rot : _P G)
  (qc : _HA rot) {F : qR rot}
  (hsz : q4 rot F ∈ ([3,4,6,8,9,10,12] : List ℕ)) :
  qO rot (.face F) = 0 := by
 rw[zv]
 have h1 : ∀ d ∈ q2 rot F,q5 rot d = 0 := by
  intro d hd
  have hdsz : _fz rot d = q4 rot F := by
   rw[← qa,(q3 rot F d).mp hd]
  unfold q5 zk
  have ha := qE j7 (qc d.fst)
  simp only[List.all_cons,List.all_nil,Bool.and_true,_bA,_bE] at ha
  have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) (_fz rot d) = 0 := by
   rw[hdsz]
   simp only[_lC,_lN,or_false] at hsz
   cases qk rot d.fst <;> cases qf rot d.fst <;>
    rcases hsz with h | h | h | h | h | h | h <;> simp_all
  simp [h0]
 have h2 : ∀ v : Fin n,z9 rot v (.face F) = 0 := fun v => by
  apply zC
  simp only[_lC,_lN,or_false] at hsz
  rcases hsz with h | h | h | h | h | h | h <;> omega
 rw[Finset.sum_eq_zero (fun d hd => by rw[h1 d hd,mul_zero]),
  Finset.sum_eq_zero (fun v _ => by rw[h2 v,mul_zero]),add_zero]
lemma jH (rot : _P G)
  (qc : _HA rot) {F : qR rot}
  (hsz : q4 rot F ∈ ([3,4,6,8,9,10,12] : List ℕ)) (v : Fin n) :
  z5 rot v (.face F) = 0 := by
 have h1 : zQ rot v (.face F) = 0 := by
  unfold zQ
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨_,hFd⟩ := _mF.mp hd
  have hdsz : _fz rot d = q4 rot F := by rw[← qa,hFd]
  unfold q5 zk
  have ha := qE j7 (qc d.fst)
  simp only[List.all_cons,List.all_nil,Bool.and_true,_bA,_bE] at ha
  have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) (_fz rot d) = 0 := by
   rw[hdsz];simp only[_lC,_lN,or_false] at hsz
   cases qk rot d.fst <;> cases qf rot d.fst <;>
    rcases hsz with h | h | h | h | h | h | h <;> simp_all
  simp [h0]
 have h2 : z9 rot v (.face F) = 0 := by
  apply zC
  simp only[_lC,_lN,or_false] at hsz
  rcases hsz with h | h | h | h | h | h | h <;> omega
 unfold z5;rw[h1,h2,add_zero]
lemma wB (rot : _P G) {u : G.Dart}
  (hu5 : _fz rot u = 5)
  (hadj : zb (q0 rot (_fs rot u).fst) = true \/
   zb (q0 rot ((_fs rot).symm u).fst) = true)
  (q1 : _HR rot) :
  qf rot u.fst = false := by
 by_contra hne
 have htrue : qf rot u.fst = true := Bool.eq_true_of_not_eq_false hne
 have hsp := of_decide_eq_true htrue
 obtain ⟨hL,_,p,_,hp_mem,_,hp5,_,_,hp1,hp2⟩ := hsp
 obtain ⟨p₀,_,_,hp0u⟩ := qm rot u.fst 5 (by rw[hL];decide)
 have hpu : p = u := by
  have h1 : p ∈ (qd G u.fst).filter (fun e => _fz rot e = 5) := _mF.mpr ⟨hp_mem,hp5⟩
  have h2 : u ∈ (qd G u.fst).filter (fun e => _fz rot e = 5) :=
   _mF.mpr ⟨(q6 _ _).mpr rfl,hu5⟩
  rw[hp0u] at h1 h2
  exact (_mS.mp h1).trans (_mS.mp h2).symm
 rw[← hpu] at hadj
 rcases hadj with h1 | h2
 . rw[qS rot q1 p] at h1;rw[h1] at hp1;simp at hp1
 . rw[ja rot p] at h2;rw[h2] at hp2;simp at hp2
lemma y4 (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF5 : q4 rot F = 5) :
  0 <= qO rot (.face F) /\
  ((∃ v : Fin n,z5 rot v (.face F) ≠ 0) ->
   (196 : ℚ) / 100000 <= qO rot (.face F) /\
   ((15 : ℚ) / 1000 <= qO rot (.face F) \/
    ∀ d ∈ q2 rot F,jb (q0 rot d.fst) = true)) := by
 have hp2_0 : ∀ v : Fin n,z9 rot v (.face F) = 0 := fun v =>
  zC rot v (by omega)
 have hcf : qO rot (.face F) = ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
  have h2 : ∑ v : Fin n,cv rot v * z9 rot v (.face F) = 0 :=
   Finset.sum_eq_zero (fun v _ => by rw[hp2_0 v,mul_zero])
  rw[zv,h2,add_zero]
 have hcardF : (q2 rot F).card = 5 := by rw[zH,hF5]
 have hdart_tab : ∀ d ∈ q2 rot F,
   let L := q0 rot d.fst
   let s := qf rot d.fst
   let w := cv rot d.fst * q5 rot d
   (zb L = true -> -(521 : ℚ) / 100000 <= w) /\
   (zS L = true -> (38 : ℚ) / 1000 <= w) /\
   (zb L = false -> zS L = false ->
    0 <= w /\
    (q5 rot d ≠ 0 -> (15 : ℚ) / 1000 <= w) /\
    ((L = [4,4,5] \/ (L = [3,4,4,5] /\ s = false)) -> (228 : ℚ) / 10000 <= w) /\
    ((4 ∈ L /\ ¬(L = [3,4,4,5] /\ s = true)) -> (15 : ℚ) / 1000 <= w)) := by
  intro d hd
  have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hd,hF5]
  have h5mem : 5 ∈ q0 rot d.fst := (qu rot d.fst 5).mpr ⟨d,rfl,hd5⟩
  have ht := qE yK (qc d.fst)
  simp only[decide_eq_true h5mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,
   List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5
    if zb (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-521) 100000
    else if zS (q0 rot d.fst) then qp (q0 rot d.fst) w 84 38 1000
    else qp (q0 rot d.fst) w 84 0 1 &&
     (if w > 0 then qp (q0 rot d.fst) w 84 15 1000 else true) &&
     (if q0 rot d.fst == [4,4,5] || (q0 rot d.fst == [3,4,4,5] && !qf rot d.fst)
      then qp (q0 rot d.fst) w 84 228 10000 else true) &&
     (if (4 ∈ q0 rot d.fst) && !(q0 rot d.fst == [3,4,4,5] && qf rot d.fst)
      then qp (q0 rot d.fst) w 84 15 1000 else true)) = true := by
   cases qk rot d.fst <;> cases qf rot d.fst <;> simp_all
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5 : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hd5];push_cast;ring
  refine ⟨?_,?_,?_⟩
  .
   intro hA
   simp only[hA,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hB
   have hAf : zb (q0 rot d.fst) = false := by
    obtain ⟨a,_,_,hL⟩ := jF.mp hB
    simp [zb,hL]
   simp only[hAf,hB,Bool.false_eq_true,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hAf hBf
   simp only[hAf,hBf,Bool.false_eq_true,↓reduceIte,_bA] at hts
   refine ⟨?_,?_,?_,?_⟩
   .
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts.1.1.1
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro hne
    have hpos_num : (0 : ℤ) < qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5 := by
     unfold q5 zk at hne;rw[hd5] at hne
     have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5 ≠ 0 := by
      intro h;rw[h] at hne;simp at hne
     omega
    have hb := hts.1.1.2;rw[if_pos hpos_num] at hb
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hb
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro h34
    have hcond : (q0 rot d.fst == [4,4,5] ||
      (q0 rot d.fst == [3,4,4,5] && !qf rot d.fst)) = true := by
     rcases h34 with h | ⟨h1,h2⟩
     . simp [h]
     . simp [h1,h2]
    have hb := hts.1.2;simp only[hcond,↓reduceIte] at hb
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hb
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro ⟨h4,hns⟩
    have hb := hts.2
    split_ifs at hb with hc
    .
     have := ql rot d.fst (qc d.fst) (by omega) (by omega) hb
     rw[hw_eq];norm_num at this ⊢;exact this
    .
     exfalso;apply hc
     simp only[decide_eq_true_eq,Bool.not_eq_true',
      Bool.and_eq_false_iff,beq_eq_false_iff_ne]
     refine ⟨h4,?_⟩
     by_cases heq : q0 rot d.fst = [3,4,4,5]
     .
      right;cases hs : qf rot d.fst
      . rfl
      . exact absurd ⟨heq,hs⟩ hns
     . left;exact heq
 set Ad := (q2 rot F).filter (fun d => zb (q0 rot d.fst) = true)
 set Bd := (q2 rot F).filter (fun d => zS (q0 rot d.fst) = true)
 have hAB_disj : Disjoint Ad Bd := by
  rw[Finset.disjoint_left];intro d h1 h2
  obtain ⟨a,_,_,hL1⟩ := wK.mp (_mF.mp h1).2
  obtain ⟨b,_,_,hL2⟩ := jF.mp (_mF.mp h2).2
  rw[hL1] at hL2;simp at hL2
 let P14 : ℕ -> Prop := fun k => 14 <= k /\ k <= 19
 have hP14_disj : ∀ d ∈ q2 rot F,¬(P14 (_fz rot (rot d)) /\ P14 (_fz rot (rot.symm d))) := by
  intro d hd ⟨h1,h2⟩
  have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hd,hF5]
  have h5mem : 5 ∈ q0 rot d.fst := (qu rot d.fst 5).mpr ⟨d,rfl,hd5⟩
  have hst := qE wY (qc d.fst)
  simp only[decide_eq_true h5mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA,decide_eq_true_eq] at hst
  have hlen1 := hst.1.1
  have hsub : ({rot d,rot.symm d} : Finset G.Dart) ⊆
    (qd G d.fst).filter (fun e => 14 <= _fz rot e /\ _fz rot e <= 19) := by
   intro e he;simp only[_mN,_mS] at he
   rcases he with rfl | rfl
   . exact _mF.mpr ⟨(q6 _ _).mpr (qx rot q1 d),h1⟩
   . exact _mF.mpr ⟨(q6 _ _).mpr (qg rot q1 d),h2⟩
  have hge2 : 2 <= ((qd G d.fst).filter (fun e => 14 <= _fz rot e /\ _fz rot e <= 19)).card := by
   rw[← Finset.card_pair (zy rot q7 q1 d)];exact Finset.card_le_card hsub
  have hcard_eq : ((qd G d.fst).filter (fun e => 14 <= _fz rot e /\ _fz rot e <= 19)).card =
    ((q0 rot d.fst).filter (fun k => decide (14 <= k /\ k <= 19))).length := by
   unfold q0
   have hcoe : (((qd G d.fst).val.map (_fz rot)).sort (· <= ·) : Multiset ℕ) =
     (qd G d.fst).val.map (_fz rot) := Multiset.sort_eq _ _
   have h1' : (((((qd G d.fst).val.map (_fz rot)).sort (· <= ·)).filter
     (fun k => decide (14 <= k /\ k <= 19))) : Multiset ℕ) =
     Multiset.filter (fun k => 14 <= k /\ k <= 19) ((qd G d.fst).val.map (_fz rot)) := by
    conv_rhs => rw[← hcoe]
    rw[Multiset.filter_coe]
   have h2' := congrArg Multiset.card h1'
   simp only[Multiset.coe_card,Multiset.filter_map,Multiset.card_map] at h2'
   rw[h2'];rfl
  omega
 have hAB_eq : Ad ∪ Bd =
   (q2 rot F).filter (fun d => P14 (_fz rot (rot d)) \/ P14 (_fz rot (rot.symm d))) := by
  ext d;simp only[_mV,_mF,Ad,Bd]
  constructor
  .
   rintro (⟨hdF,hA⟩ | ⟨hdF,hB⟩)
   .
    refine ⟨hdF,?_⟩
    have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
    obtain ⟨a,ha14,ha19,hL⟩ := wK.mp hA
    have hrot3 := qe rot q7 q1 hL
    rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
    . omega
    . right;exact ⟨by omega,by omega⟩
    . left;exact ⟨by omega,by omega⟩
    . omega
   .
    refine ⟨hdF,?_⟩
    have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
    obtain ⟨a,ha14,ha19,hL⟩ := jF.mp hB
    have hrot3 := qe rot q7 q1 hL
    rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
    . omega
    . right;exact ⟨by omega,by omega⟩
    . left;exact ⟨by omega,by omega⟩
    . omega
  .
   rintro ⟨hdF,hP⟩
   have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
   have h5mem : 5 ∈ q0 rot d.fst := (qu rot d.fst 5).mpr ⟨d,rfl,hd5⟩
   have hst := qE wY (qc d.fst)
   simp only[decide_eq_true h5mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA] at hst
   have hany : (q0 rot d.fst).any (fun k => decide (14 <= k /\ k <= 19)) = true := by
    rw[List.any_eq_true]
    rcases hP with h1 | h2
    . exact ⟨_fz rot (rot d),zz rot q1 d,by simp [P14] at h1 ⊢;exact h1⟩
    . exact ⟨_fz rot (rot.symm d),z3 rot q1 d,by simp [P14] at h2 ⊢;exact h2⟩
   have hAB' := hst.1.2;simp only[hany,↓reduceIte] at hAB'
   rcases Bool.or_eq_true_iff.mp hAB' with hA | hB
   . left;exact ⟨hdF,hA⟩
   . right;exact ⟨hdF,hB⟩
 have hAB_even : Even (Ad.card + Bd.card) := by
  rw[← Finset.card_union_of_disjoint hAB_disj,hAB_eq,zi rot F P14 hP14_disj]
  exact ⟨_,by ring⟩
 have hAB_le5 : Ad.card + Bd.card <= 5 := by
  rw[← Finset.card_union_of_disjoint hAB_disj,← hcardF]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
 have hAd_sum : -(521 : ℚ) / 100000 * (Ad.card : ℚ) <=
   ∑ d ∈ Ad,cv rot d.fst * q5 rot d := by
  calc
   -(521 : ℚ) / 100000 * (Ad.card : ℚ)
    = ∑ _d ∈ Ad,(-(521 : ℚ) / 100000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
   _ <= ∑ d ∈ Ad,cv rot d.fst * q5 rot d :=
    Finset.sum_le_sum fun d hd => (hdart_tab d (_mF.mp hd).1).1 (_mF.mp hd).2
 have hnonAd_nn : ∀ d ∈ q2 rot F \ Ad,0 <= cv rot d.fst * q5 rot d := by
  intro d hd
  obtain ⟨hdF,hdnotA⟩ := Finset.mem_sdiff.mp hd
  have hAf : zb (q0 rot d.fst) = false := by
   cases h : zb (q0 rot d.fst)
   . rfl
   . exact absurd (_mF.mpr ⟨hdF,h⟩) hdnotA
  by_cases hB : zS (q0 rot d.fst) = true
  . linarith [(hdart_tab d hdF).2.1 hB]
  . exact ((hdart_tab d hdF).2.2 hAf (Bool.eq_false_iff.mpr hB)).1
 have hsplit : qO rot (.face F) =
   (∑ d ∈ Ad,cv rot d.fst * q5 rot d) +
   (∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d) := by
  rw[hcf,← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
 by_cases hA0 : Ad.card = 0
 .
  have hAd0 : Ad = ∅ := Finset.card_eq_zero.mp hA0
  have hsum_nn : 0 <= ∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d :=
   Finset.sum_nonneg hnonAd_nn
  have hnn : 0 <= qO rot (.face F) := by
   rw[hsplit];rw[hAd0,Finset.sum_empty,zero_add] at *;exact hsum_nn
  refine ⟨hnn,fun ⟨v,hv⟩ => ?_⟩
  have hex_d : ∃ d ∈ q2 rot F,q5 rot d ≠ 0 := by
   by_contra hall;push Not at hall
   apply hv;unfold z5;rw[hp2_0 v,add_zero];unfold zQ
   refine Finset.sum_eq_zero fun d hd => ?_
   exact hall d ((q3 rot F d).mpr (_mF.mp hd).2)
  obtain ⟨d,hdF,hdne⟩ := hex_d
  have hd_sdiff : d ∈ q2 rot F \ Ad := by rw[hAd0];simp [hdF]
  have hAf : zb (q0 rot d.fst) = false := by
   cases h : zb (q0 rot d.fst);· rfl
   . exfalso;have : d ∈ Ad := _mF.mpr ⟨hdF,h⟩;rw[hAd0] at this;simp at this
  have hd_ge : (15 : ℚ) / 1000 <= cv rot d.fst * q5 rot d := by
   by_cases hB : zS (q0 rot d.fst) = true
   . linarith [(hdart_tab d hdF).2.1 hB]
   . exact ((hdart_tab d hdF).2.2 hAf (Bool.eq_false_iff.mpr hB)).2.1 hdne
  have hge15 : (15 : ℚ) / 1000 <= qO rot (.face F) := by
   have hs := hd_ge.trans (Finset.single_le_sum hnonAd_nn hd_sdiff)
   rw[hsplit];rw[hAd0,Finset.sum_empty,zero_add] at *;exact hs
  exact ⟨by linarith,Or.inl hge15⟩
 ·
  by_cases hBpos : 1 <= Bd.card
  .
   obtain ⟨d,hdB⟩ := Finset.card_pos.mp (by omega : 0 < Bd.card)
   have hdF : d ∈ q2 rot F := (_mF.mp hdB).1
   have hd_sdiff : d ∈ q2 rot F \ Ad :=
    Finset.mem_sdiff.mpr ⟨hdF,Finset.disjoint_right.mp hAB_disj hdB⟩
   have hd_ge : (38 : ℚ) / 1000 <= cv rot d.fst * q5 rot d :=
    (hdart_tab d hdF).2.1 (_mF.mp hdB).2
   have hA_le3 : Ad.card <= 3 := by obtain ⟨k,hk⟩ := hAB_even;omega
   have hA_Q : (Ad.card : ℚ) <= 3 := by exact_mod_cast hA_le3
   have hsum_ge : (38 : ℚ) / 1000 <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x :=
    hd_ge.trans (Finset.single_le_sum hnonAd_nn hd_sdiff)
   have hge15 : (15 : ℚ) / 1000 <= qO rot (.face F) := by rw[hsplit];linarith
   exact ⟨by linarith,fun _ => ⟨by linarith,Or.inl hge15⟩⟩
  ·
   have hB0 : Bd.card = 0 := by omega
   have hA24 : Ad.card = 2 \/ Ad.card = 4 := by obtain ⟨k,hk⟩ := hAB_even;omega
   have hA_out4 : ∀ e ∈ Ad,_fs rot e ∉ Ad -> _fz rot (rot e) = 4 := by
    intro e he hfe
    obtain ⟨heF,heA⟩ := _mF.mp he
    have he5 : _fz rot e = 5 := by rw[← qa,(q3 rot F e).mp heF,hF5]
    obtain ⟨a,ha14,ha19,hL⟩ := wK.mp heA
    have hrot3 := qe rot q7 q1 hL
    rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
    . omega
    . exact h1
    .
     exfalso;apply hfe
     have hfeF := q9 rot F heF
     have hmem_fe : _fs rot e ∈ Ad ∪ Bd := by
      rw[hAB_eq];exact _mF.mpr ⟨hfeF,Or.inr (by rw[q8,h1];exact ⟨ha14,ha19⟩)⟩
     have hBd0 : Bd = ∅ := Finset.card_eq_zero.mp hB0
     rw[hBd0,Finset.union_empty] at hmem_fe;exact hmem_fe
    . omega
   have hA_in4 : ∀ e ∈ Ad,(_fs rot).symm e ∉ Ad -> _fz rot (rot.symm e) = 4 := by
    intro e he hpe
    obtain ⟨heF,heA⟩ := _mF.mp he
    have he5 : _fz rot e = 5 := by rw[← qa,(q3 rot F e).mp heF,hF5]
    obtain ⟨a,ha14,ha19,hL⟩ := wK.mp heA
    have hrot3 := qe rot q7 q1 hL
    rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
    . omega
    .
     exfalso;apply hpe
     have hpeF := qn rot F heF
     have hmem_pe : (_fs rot).symm e ∈ Ad ∪ Bd := by
      rw[hAB_eq];exact _mF.mpr ⟨hpeF,Or.inl (by rw[qw,h2];exact ⟨ha14,ha19⟩)⟩
     have hBd0 : Bd = ∅ := Finset.card_eq_zero.mp hB0
     rw[hBd0,Finset.union_empty] at hmem_pe;exact hmem_pe
    . exact h2
    . omega
   have hAd_sub : Ad ⊆ q2 rot F := Finset.filter_subset _ _
   rcases hA24 with hA2 | hA4
   ·
    obtain ⟨u,hu,w,hw,huw,hfu,hpw⟩ := wx rot F
     hAd_sub (Finset.card_pos.mp (by omega)) (by omega)
    have hBd0 : Bd = ∅ := Finset.card_eq_zero.mp hB0
    have hu_ge : (15 : ℚ) / 1000 <= cv rot u.fst * q5 rot u := by
     obtain ⟨huF,hunotA⟩ := Finset.mem_sdiff.mp hu
     have hu5 : _fz rot u = 5 := by rw[← qa,(q3 rot F u).mp huF,hF5]
     have h4u : _fz rot (rot u) = 4 := by
      have := hA_in4 (_fs rot u) hfu (by rw[qD];exact hunotA)
      rwa[q8] at this
     have h4mem : 4 ∈ q0 rot u.fst := by rw[← h4u];exact zz rot q1 u
     have hns : qf rot u.fst = false :=
      wB rot hu5 (Or.inl (_mF.mp hfu).2) q1
     have hAf : zb (q0 rot u.fst) = false := by
      cases h : zb (q0 rot u.fst);· rfl
      . exact absurd (_mF.mpr ⟨huF,h⟩) hunotA
     have hBf : zS (q0 rot u.fst) = false := by
      cases h : zS (q0 rot u.fst);· rfl
      . exfalso;have : u ∈ Bd := _mF.mpr ⟨huF,h⟩;rw[hBd0] at this;simp at this
     exact ((hdart_tab u huF).2.2 hAf hBf).2.2.2 ⟨h4mem,by simp [hns]⟩
    have hw_ge : (15 : ℚ) / 1000 <= cv rot w.fst * q5 rot w := by
     obtain ⟨hwF,hwnotA⟩ := Finset.mem_sdiff.mp hw
     have hw5 : _fz rot w = 5 := by rw[← qa,(q3 rot F w).mp hwF,hF5]
     have h4w : _fz rot (rot.symm w) = 4 := by
      have := hA_out4 ((_fs rot).symm w) hpw (by rw[qs];exact hwnotA)
      rwa[qw] at this
     have h4mem : 4 ∈ q0 rot w.fst := by rw[← h4w];exact z3 rot q1 w
     have hns : qf rot w.fst = false :=
      wB rot hw5 (Or.inr (_mF.mp hpw).2) q1
     have hAf : zb (q0 rot w.fst) = false := by
      cases h : zb (q0 rot w.fst);· rfl
      . exact absurd (_mF.mpr ⟨hwF,h⟩) hwnotA
     have hBf : zS (q0 rot w.fst) = false := by
      cases h : zS (q0 rot w.fst);· rfl
      . exfalso;have : w ∈ Bd := _mF.mpr ⟨hwF,h⟩;rw[hBd0] at this;simp at this
     exact ((hdart_tab w hwF).2.2 hAf hBf).2.2.2 ⟨h4mem,by simp [hns]⟩
    have hsub2 : ({u,w} : Finset G.Dart) ⊆ q2 rot F \ Ad := by
     intro x hx;simp only[_mN,_mS] at hx
     rcases hx with rfl | rfl <;> assumption
    have hsum2 : (30 : ℚ) / 1000 <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x := by
     calc
      (30 : ℚ) / 1000 <= cv rot u.fst * q5 rot u + cv rot w.fst * q5 rot w := by linarith
      _ = ∑ x ∈ ({u,w} : Finset G.Dart),cv rot x.fst * q5 rot x := by
        rw[Finset.sum_pair huw]
      _ <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x hx _ => hnonAd_nn x hx)
    have hge15 : (15 : ℚ) / 1000 <= qO rot (.face F) := by
     rw[hsplit];rw[hA2] at hAd_sum;norm_num at hAd_sum;linarith
    exact ⟨by linarith,fun _ => ⟨by linarith,Or.inl hge15⟩⟩
   ·
    have hsdiff_card : (q2 rot F \ Ad).card = 1 := by
     have := Finset.card_sdiff_add_card_eq_card hAd_sub
     omega
    obtain ⟨u,hu_uniq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hu : u ∈ q2 rot F \ Ad := by rw[hu_uniq];simp
    obtain ⟨huF,hunotA⟩ := Finset.mem_sdiff.mp hu
    have hu5 : _fz rot u = 5 := by rw[← qa,(q3 rot F u).mp huF,hF5]
    have hfu : _fs rot u ∈ Ad := by
     by_contra hnot
     have hmem : _fs rot u ∈ q2 rot F \ Ad :=
      Finset.mem_sdiff.mpr ⟨q9 rot F huF,hnot⟩
     rw[hu_uniq] at hmem
     have heq : _fs rot u = u := _mS.mp hmem
     have := qB rot u (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq)
     omega
    have hpu : (_fs rot).symm u ∈ Ad := by
     by_contra hnot
     have hmem : (_fs rot).symm u ∈ q2 rot F \ Ad :=
      Finset.mem_sdiff.mpr ⟨qn rot F huF,hnot⟩
     rw[hu_uniq] at hmem
     have heq : (_fs rot).symm u = u := _mS.mp hmem
     have heq' : _fs rot u = u := by
      calc
       _fs rot u = _fs rot ((_fs rot).symm u) := by rw[heq]
       _ = u := qs (_fs rot) u
     have := qB rot u (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq')
     omega
    have h4out : _fz rot (rot u) = 4 := by
     have := hA_in4 (_fs rot u) hfu (by rw[qD];exact hunotA)
     rwa[q8] at this
    have h4in : _fz rot (rot.symm u) = 4 := by
     have := hA_out4 ((_fs rot).symm u) hpu (by rw[qs];exact hunotA)
     rwa[qw] at this
    have hcnt4 : 2 <= (q0 rot u.fst).count 4 :=
     qt rot q7 q1 u h4out h4in
    have h5mem : 5 ∈ q0 rot u.fst := (qu rot u.fst 5).mpr ⟨u,rfl,hu5⟩
    have hst := qE wY (qc u.fst)
    simp only[decide_eq_true h5mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA,decide_eq_true_eq] at hst
    have hu_type : q0 rot u.fst = [4,4,5] \/ q0 rot u.fst = [3,4,4,5] := by
     have := hst.2;simp only[hcnt4,↓reduceIte,_bO,_bE] at this;exact this
    have hns : qf rot u.fst = false :=
     wB rot hu5 (Or.inl (_mF.mp hfu).2) q1
    have hAf : zb (q0 rot u.fst) = false := by rcases hu_type with h | h <;> simp [zb,h]
    have hBf : zS (q0 rot u.fst) = false := by rcases hu_type with h | h <;> simp [zS,h]
    have hu_ge : (228 : ℚ) / 10000 <= cv rot u.fst * q5 rot u :=
     ((hdart_tab u huF).2.2 hAf hBf).2.2.1 (hu_type.imp id (fun h => ⟨h,hns⟩))
    have hge : (196 : ℚ) / 100000 <= qO rot (.face F) := by
     rw[hsplit,hu_uniq,Finset.sum_singleton]
     rw[hA4] at hAd_sum;norm_num at hAd_sum;linarith
    refine ⟨by linarith,fun _ => ⟨hge,Or.inr ?_⟩⟩
    intro d hdF
    by_cases hdA : d ∈ Ad
    .
     have hA := (_mF.mp hdA).2
     unfold jb;simp [hA]
    .
     have hdu : d = u := _mS.mp (by rw[← hu_uniq];exact Finset.mem_sdiff.mpr ⟨hdF,hdA⟩)
     subst hdu;unfold jb;rcases hu_type with h | h <;> simp [h]
lemma yF (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF7 : q4 rot F = 7) :
  0 <= qO rot (.face F) /\
  ((∃ v : Fin n,z5 rot v (.face F) ≠ 0) -> (12 : ℚ) / 10000 <= qO rot (.face F)) := by
 have hp2_0 : ∀ v : Fin n,z9 rot v (.face F) = 0 := fun v =>
  zC rot v (by omega)
 have hcf : qO rot (.face F) = ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
  have h2 : ∑ v : Fin n,cv rot v * z9 rot v (.face F) = 0 :=
   Finset.sum_eq_zero (fun v _ => by rw[hp2_0 v,mul_zero])
  rw[zv,h2,add_zero]
 have hcardF : (q2 rot F).card = 7 := by rw[zH,hF7]
 have hdart_tab : ∀ d ∈ q2 rot F,
   let L := q0 rot d.fst
   let w := cv rot d.fst * q5 rot d
   (zM L = true -> -(57 : ℚ) / 10000 <= w) /\
   (w5 L = true -> (38 : ℚ) / 1000 <= w) /\
   (zM L = false -> w5 L = false ->
    0 <= w /\
    (q5 rot d ≠ 0 -> (12 : ℚ) / 1000 <= w) /\
    (L = [4,4,7] -> (133 : ℚ) / 1000 <= w) /\
    (4 ∈ L -> (12 : ℚ) / 1000 <= w)) := by
  intro d hd
  have hd7 : _fz rot d = 7 := by rw[← qa,(q3 rot F d).mp hd,hF7]
  have h7mem : 7 ∈ q0 rot d.fst := (qu rot d.fst 7).mpr ⟨d,rfl,hd7⟩
  have ht := qE yL (qc d.fst)
  simp only[decide_eq_true h7mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,
   List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 7
    if zM (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-57) 10000
    else if w5 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 38 1000
    else qp (q0 rot d.fst) w 84 0 1 &&
     (if w > 0 then qp (q0 rot d.fst) w 84 12 1000 else true) &&
     (if q0 rot d.fst == [4,4,7] then qp (q0 rot d.fst) w 84 133 1000 else true) &&
     (if 4 ∈ q0 rot d.fst then qp (q0 rot d.fst) w 84 12 1000 else true)) = true := by
   cases qk rot d.fst <;> cases qf rot d.fst <;> simp_all
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 7 : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hd7];push_cast;ring
  refine ⟨?_,?_,?_⟩
  .
   intro hA;simp only[hA,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hB
   have hAf : zM (q0 rot d.fst) = false := by
    unfold zM w5 at *;simp at hB ⊢;rcases hB with h | h <;> simp [h]
   simp only[hAf,hB,Bool.false_eq_true,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hAf hBf
   simp only[hAf,hBf,Bool.false_eq_true,↓reduceIte,_bA] at hts
   refine ⟨?_,?_,?_,?_⟩
   .
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts.1.1.1
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro hne
    have hpos_num : (0 : ℤ) < qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 7 := by
     unfold q5 zk at hne;rw[hd7] at hne
     have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 7 ≠ 0 := by
      intro h;rw[h] at hne;simp at hne
     omega
    have hb := hts.1.1.2;rw[if_pos hpos_num] at hb
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hb
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro h447
    have hbeq : (q0 rot d.fst == [4,4,7]) = true := _bE.mpr h447
    have hb := hts.1.2;simp only[hbeq,↓reduceIte] at hb
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hb
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro h4
    have hb := hts.2;rw[if_pos h4] at hb
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hb
    rw[hw_eq];norm_num at this ⊢;exact this
 set Ad := (q2 rot F).filter (fun d => zM (q0 rot d.fst) = true)
 set Bd := (q2 rot F).filter (fun d => w5 (q0 rot d.fst) = true)
 have hAB_disj : Disjoint Ad Bd := by
  rw[Finset.disjoint_left];intro d h1 h2
  have hA := (_mF.mp h1).2
  have hB := (_mF.mp h2).2
  unfold zM at hA;unfold w5 at hB;simp at hA hB
  rcases hA with h | h <;> rcases hB with h' | h' <;> simp [h] at h'
 let P89 : ℕ -> Prop := fun k => k = 8 \/ k = 9
 have hP89_disj : ∀ d ∈ q2 rot F,¬(P89 (_fz rot (rot d)) /\ P89 (_fz rot (rot.symm d))) := by
  intro d hd ⟨h1,h2⟩
  have hd7 : _fz rot d = 7 := by rw[← qa,(q3 rot F d).mp hd,hF7]
  have h7mem : 7 ∈ q0 rot d.fst := (qu rot d.fst 7).mpr ⟨d,rfl,hd7⟩
  have hst := qE wQ (qc d.fst)
  simp only[decide_eq_true h7mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA,decide_eq_true_eq] at hst
  have hlen1 := hst.1.1
  have hsub : ({rot d,rot.symm d} : Finset G.Dart) ⊆
    (qd G d.fst).filter (fun e => _fz rot e = 8 \/ _fz rot e = 9) := by
   intro e he;simp only[_mN,_mS] at he
   rcases he with rfl | rfl
   . exact _mF.mpr ⟨(q6 _ _).mpr (qx rot q1 d),h1⟩
   . exact _mF.mpr ⟨(q6 _ _).mpr (qg rot q1 d),h2⟩
  have hge2 : 2 <= ((qd G d.fst).filter (fun e => _fz rot e = 8 \/ _fz rot e = 9)).card := by
   rw[← Finset.card_pair (zy rot q7 q1 d)];exact Finset.card_le_card hsub
  have hcard_eq : ((qd G d.fst).filter (fun e => _fz rot e = 8 \/ _fz rot e = 9)).card =
    ((q0 rot d.fst).filter (fun k => k == 8 || k == 9)).length := by
   unfold q0
   have hcoe : (((qd G d.fst).val.map (_fz rot)).sort (· <= ·) : Multiset ℕ) =
     (qd G d.fst).val.map (_fz rot) := Multiset.sort_eq _ _
   have h1' : (((((qd G d.fst).val.map (_fz rot)).sort (· <= ·)).filter
     (fun k => k == 8 || k == 9)) : Multiset ℕ) =
     Multiset.filter (fun k => k = 8 \/ k = 9) ((qd G d.fst).val.map (_fz rot)) := by
    conv_rhs => rw[← hcoe]
    rw[Multiset.filter_coe]
    congr 1;apply List.filter_congr;intro k _
    by_cases h : k = 8 \/ k = 9
    . simp [h]
    . push Not at h;simp [h]
   have h2' := congrArg Multiset.card h1'
   simp only[Multiset.coe_card,Multiset.filter_map,Multiset.card_map] at h2'
   rw[h2'];rfl
  omega
 have hAB_eq : Ad ∪ Bd =
   (q2 rot F).filter (fun d => P89 (_fz rot (rot d)) \/ P89 (_fz rot (rot.symm d))) := by
  ext d;simp only[_mV,_mF,Ad,Bd]
  constructor
  .
   rintro (⟨hdF,hA⟩ | ⟨hdF,hB⟩)
   .
    refine ⟨hdF,?_⟩
    have hd7 : _fz rot d = 7 := by rw[← qa,(q3 rot F d).mp hdF,hF7]
    unfold zM at hA;simp at hA
    rcases hA with hL | hL <;> (
     have hrot3 := qe rot q7 q1 hL
     rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
     . omega
     . right;simp [P89,h2]
     . left;simp [P89,h1]
     . omega)
   .
    refine ⟨hdF,?_⟩
    have hd7 : _fz rot d = 7 := by rw[← qa,(q3 rot F d).mp hdF,hF7]
    unfold w5 at hB;simp at hB
    rcases hB with hL | hL <;> (
     have hrot3 := qe rot q7 q1 hL
     rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
     . omega
     . right;simp [P89,h2]
     . left;simp [P89,h1]
     . omega)
  .
   rintro ⟨hdF,hP⟩
   have hd7 : _fz rot d = 7 := by rw[← qa,(q3 rot F d).mp hdF,hF7]
   have h7mem : 7 ∈ q0 rot d.fst := (qu rot d.fst 7).mpr ⟨d,rfl,hd7⟩
   have hst := qE wQ (qc d.fst)
   simp only[decide_eq_true h7mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA] at hst
   have hany : (q0 rot d.fst).any (fun k => k == 8 || k == 9) = true := by
    rw[List.any_eq_true]
    rcases hP with h1 | h2
    . exact ⟨_fz rot (rot d),zz rot q1 d,by simp [P89] at h1 ⊢;exact h1⟩
    . exact ⟨_fz rot (rot.symm d),z3 rot q1 d,by simp [P89] at h2 ⊢;exact h2⟩
   have hAB' := hst.1.2;simp only[hany,↓reduceIte] at hAB'
   rcases Bool.or_eq_true_iff.mp hAB' with hA | hB
   . left;exact ⟨hdF,hA⟩
   . right;exact ⟨hdF,hB⟩
 have hAB_even : Even (Ad.card + Bd.card) := by
  rw[← Finset.card_union_of_disjoint hAB_disj,hAB_eq,zi rot F P89 hP89_disj]
  exact ⟨_,by ring⟩
 have hAB_le7 : Ad.card + Bd.card <= 7 := by
  rw[← Finset.card_union_of_disjoint hAB_disj,← hcardF]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
 have hAd_sum : -(57 : ℚ) / 10000 * (Ad.card : ℚ) <=
   ∑ d ∈ Ad,cv rot d.fst * q5 rot d := by
  calc
   -(57 : ℚ) / 10000 * (Ad.card : ℚ)
    = ∑ _d ∈ Ad,(-(57 : ℚ) / 10000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
   _ <= ∑ d ∈ Ad,cv rot d.fst * q5 rot d :=
    Finset.sum_le_sum fun d hd => (hdart_tab d (_mF.mp hd).1).1 (_mF.mp hd).2
 have hnonAd_nn : ∀ d ∈ q2 rot F \ Ad,0 <= cv rot d.fst * q5 rot d := by
  intro d hd
  obtain ⟨hdF,hdnotA⟩ := Finset.mem_sdiff.mp hd
  have hAf : zM (q0 rot d.fst) = false := by
   cases h : zM (q0 rot d.fst);· rfl
   . exact absurd (_mF.mpr ⟨hdF,h⟩) hdnotA
  by_cases hB : w5 (q0 rot d.fst) = true
  . linarith [(hdart_tab d hdF).2.1 hB]
  . exact ((hdart_tab d hdF).2.2 hAf (Bool.eq_false_iff.mpr hB)).1
 have hsplit : qO rot (.face F) =
   (∑ d ∈ Ad,cv rot d.fst * q5 rot d) +
   (∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d) := by
  rw[hcf,← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
 by_cases hA0 : Ad.card = 0
 .
  have hAd0 : Ad = ∅ := Finset.card_eq_zero.mp hA0
  have hsum_nn : 0 <= ∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d :=
   Finset.sum_nonneg hnonAd_nn
  have hnn : 0 <= qO rot (.face F) := by
   rw[hsplit];rw[hAd0,Finset.sum_empty,zero_add] at *;exact hsum_nn
  refine ⟨hnn,fun ⟨v,hv⟩ => ?_⟩
  have hex_d : ∃ d ∈ q2 rot F,q5 rot d ≠ 0 := by
   by_contra hall;push Not at hall
   apply hv;unfold z5;rw[hp2_0 v,add_zero];unfold zQ
   refine Finset.sum_eq_zero fun d hd => hall d ((q3 rot F d).mpr (_mF.mp hd).2)
  obtain ⟨d,hdF,hdne⟩ := hex_d
  have hd_sdiff : d ∈ q2 rot F \ Ad := by rw[hAd0];simp [hdF]
  have hAf : zM (q0 rot d.fst) = false := by
   cases h : zM (q0 rot d.fst);· rfl
   . exfalso;have : d ∈ Ad := _mF.mpr ⟨hdF,h⟩;rw[hAd0] at this;simp at this
  have hd_ge : (12 : ℚ) / 1000 <= cv rot d.fst * q5 rot d := by
   by_cases hB : w5 (q0 rot d.fst) = true
   . linarith [(hdart_tab d hdF).2.1 hB]
   . exact ((hdart_tab d hdF).2.2 hAf (Bool.eq_false_iff.mpr hB)).2.1 hdne
  have hge12 : (12 : ℚ) / 1000 <= qO rot (.face F) := by
   have hs := hd_ge.trans (Finset.single_le_sum hnonAd_nn hd_sdiff)
   rw[hsplit];rw[hAd0,Finset.sum_empty,zero_add] at *;exact hs
  linarith
 .
  by_cases hBpos : 1 <= Bd.card
  .
   obtain ⟨d,hdB⟩ := Finset.card_pos.mp (by omega : 0 < Bd.card)
   have hdF : d ∈ q2 rot F := (_mF.mp hdB).1
   have hd_sdiff : d ∈ q2 rot F \ Ad :=
    Finset.mem_sdiff.mpr ⟨hdF,Finset.disjoint_right.mp hAB_disj hdB⟩
   have hd_ge : (38 : ℚ) / 1000 <= cv rot d.fst * q5 rot d :=
    (hdart_tab d hdF).2.1 (_mF.mp hdB).2
   have hA_le5 : Ad.card <= 5 := by obtain ⟨k,hk⟩ := hAB_even;omega
   have hA_Q : (Ad.card : ℚ) <= 5 := by exact_mod_cast hA_le5
   have hsum_ge : (38 : ℚ) / 1000 <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x :=
    hd_ge.trans (Finset.single_le_sum hnonAd_nn hd_sdiff)
   have hge : (12 : ℚ) / 10000 <= qO rot (.face F) := by rw[hsplit];linarith
   exact ⟨by linarith,fun _ => hge⟩
  .
   have hB0 : Bd.card = 0 := by omega
   have hBd0 : Bd = ∅ := Finset.card_eq_zero.mp hB0
   have hA_cases : Ad.card <= 4 \/ Ad.card = 6 := by obtain ⟨k,hk⟩ := hAB_even;omega
   have hA_out4 : ∀ e ∈ Ad,_fs rot e ∉ Ad -> _fz rot (rot e) = 4 := by
    intro e he hfe
    obtain ⟨heF,heA⟩ := _mF.mp he
    have he7 : _fz rot e = 7 := by rw[← qa,(q3 rot F e).mp heF,hF7]
    unfold zM at heA;simp at heA
    rcases heA with hL | hL <;> (
     have hrot3 := qe rot q7 q1 hL
     rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
     . omega
     . exact h1
     .
      exfalso;apply hfe
      have hfeF := q9 rot F heF
      have hmem_fe : _fs rot e ∈ Ad ∪ Bd := by
       rw[hAB_eq];exact _mF.mpr ⟨hfeF,Or.inr (by rw[q8,h1];simp [P89])⟩
      rw[hBd0,Finset.union_empty] at hmem_fe;exact hmem_fe
     . omega)
   have hA_in4 : ∀ e ∈ Ad,(_fs rot).symm e ∉ Ad -> _fz rot (rot.symm e) = 4 := by
    intro e he hpe
    obtain ⟨heF,heA⟩ := _mF.mp he
    have he7 : _fz rot e = 7 := by rw[← qa,(q3 rot F e).mp heF,hF7]
    unfold zM at heA;simp at heA
    rcases heA with hL | hL <;> (
     have hrot3 := qe rot q7 q1 hL
     rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
     . omega
     .
      exfalso;apply hpe
      have hpeF := qn rot F heF
      have hmem_pe : (_fs rot).symm e ∈ Ad ∪ Bd := by
       rw[hAB_eq];exact _mF.mpr ⟨hpeF,Or.inl (by rw[qw,h2];simp [P89])⟩
      rw[hBd0,Finset.union_empty] at hmem_pe;exact hmem_pe
     . exact h2
     . omega)
   have hAd_sub : Ad ⊆ q2 rot F := Finset.filter_subset _ _
   rcases hA_cases with hAle4 | hA6
   ·
    obtain ⟨u,hu,w,hw,huw,hfu,hpw⟩ := wx rot F
     hAd_sub (Finset.card_pos.mp (by omega)) (by omega)
    have hu_ge : (12 : ℚ) / 1000 <= cv rot u.fst * q5 rot u := by
     obtain ⟨huF,hunotA⟩ := Finset.mem_sdiff.mp hu
     have h4u : _fz rot (rot u) = 4 := by
      have := hA_in4 (_fs rot u) hfu (by rw[qD];exact hunotA)
      rwa[q8] at this
     have h4mem : 4 ∈ q0 rot u.fst := by rw[← h4u];exact zz rot q1 u
     have hAf : zM (q0 rot u.fst) = false := by
      cases h : zM (q0 rot u.fst);· rfl
      . exact absurd (_mF.mpr ⟨huF,h⟩) hunotA
     have hBf : w5 (q0 rot u.fst) = false := by
      cases h : w5 (q0 rot u.fst);· rfl
      . exfalso;have : u ∈ Bd := _mF.mpr ⟨huF,h⟩;rw[hBd0] at this;simp at this
     exact ((hdart_tab u huF).2.2 hAf hBf).2.2.2 h4mem
    have hw_ge : (12 : ℚ) / 1000 <= cv rot w.fst * q5 rot w := by
     obtain ⟨hwF,hwnotA⟩ := Finset.mem_sdiff.mp hw
     have h4w : _fz rot (rot.symm w) = 4 := by
      have := hA_out4 ((_fs rot).symm w) hpw (by rw[qs];exact hwnotA)
      rwa[qw] at this
     have h4mem : 4 ∈ q0 rot w.fst := by rw[← h4w];exact z3 rot q1 w
     have hAf : zM (q0 rot w.fst) = false := by
      cases h : zM (q0 rot w.fst);· rfl
      . exact absurd (_mF.mpr ⟨hwF,h⟩) hwnotA
     have hBf : w5 (q0 rot w.fst) = false := by
      cases h : w5 (q0 rot w.fst);· rfl
      . exfalso;have : w ∈ Bd := _mF.mpr ⟨hwF,h⟩;rw[hBd0] at this;simp at this
     exact ((hdart_tab w hwF).2.2 hAf hBf).2.2.2 h4mem
    have hsub2 : ({u,w} : Finset G.Dart) ⊆ q2 rot F \ Ad := by
     intro x hx;simp only[_mN,_mS] at hx
     rcases hx with rfl | rfl <;> assumption
    have hsum2 : (24 : ℚ) / 1000 <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x := by
     calc
      (24 : ℚ) / 1000 <= cv rot u.fst * q5 rot u + cv rot w.fst * q5 rot w := by linarith
      _ = ∑ x ∈ ({u,w} : Finset G.Dart),cv rot x.fst * q5 rot x := by rw[Finset.sum_pair huw]
      _ <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x hx _ => hnonAd_nn x hx)
    have hAQ : (Ad.card : ℚ) <= 4 := by exact_mod_cast hAle4
    have hge : (12 : ℚ) / 10000 <= qO rot (.face F) := by rw[hsplit];linarith
    exact ⟨by linarith,fun _ => hge⟩
   ·
    have hsdiff_card : (q2 rot F \ Ad).card = 1 := by
     have := Finset.card_sdiff_add_card_eq_card hAd_sub
     omega
    obtain ⟨u,hu_uniq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hu : u ∈ q2 rot F \ Ad := by rw[hu_uniq];simp
    obtain ⟨huF,hunotA⟩ := Finset.mem_sdiff.mp hu
    have hu7 : _fz rot u = 7 := by rw[← qa,(q3 rot F u).mp huF,hF7]
    have hfu : _fs rot u ∈ Ad := by
     by_contra hnot
     have hmem : _fs rot u ∈ q2 rot F \ Ad :=
      Finset.mem_sdiff.mpr ⟨q9 rot F huF,hnot⟩
     rw[hu_uniq] at hmem
     have heq : _fs rot u = u := _mS.mp hmem
     have := qB rot u (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq)
     omega
    have hpu : (_fs rot).symm u ∈ Ad := by
     by_contra hnot
     have hmem : (_fs rot).symm u ∈ q2 rot F \ Ad :=
      Finset.mem_sdiff.mpr ⟨qn rot F huF,hnot⟩
     rw[hu_uniq] at hmem
     have heq : (_fs rot).symm u = u := _mS.mp hmem
     have heq' : _fs rot u = u := by
      calc
       _fs rot u = _fs rot ((_fs rot).symm u) := by rw[heq]
       _ = u := qs (_fs rot) u
     have := qB rot u (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq')
     omega
    have h4out : _fz rot (rot u) = 4 := by
     have := hA_in4 (_fs rot u) hfu (by rw[qD];exact hunotA)
     rwa[q8] at this
    have h4in : _fz rot (rot.symm u) = 4 := by
     have := hA_out4 ((_fs rot).symm u) hpu (by rw[qs];exact hunotA)
     rwa[qw] at this
    have hcnt4 : 2 <= (q0 rot u.fst).count 4 :=
     qt rot q7 q1 u h4out h4in
    have h7mem : 7 ∈ q0 rot u.fst := (qu rot u.fst 7).mpr ⟨u,rfl,hu7⟩
    have hst := qE wQ (qc u.fst)
    simp only[decide_eq_true h7mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA,decide_eq_true_eq] at hst
    have hu_type : q0 rot u.fst = [4,4,7] := by
     have := hst.2;simp only[hcnt4,↓reduceIte,_bE] at this;exact this
    have hu_ge : (133 : ℚ) / 1000 <= cv rot u.fst * q5 rot u :=
     ((hdart_tab u huF).2.2 (by simp [zM,hu_type]) (by simp [w5,hu_type])).2.2.1 hu_type
    have hge : (12 : ℚ) / 10000 <= qO rot (.face F) := by
     rw[hsplit,hu_uniq,Finset.sum_singleton];rw[hA6] at hAd_sum;norm_num at hAd_sum;linarith
    exact ⟨by linarith,fun _ => hge⟩
lemma yA (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF19 : q4 rot F = 19) :
  0 <= qO rot (.face F) /\
  ((∃ v : Fin n,z5 rot v (.face F) ≠ 0) -> (65 : ℚ) / 10000 <= qO rot (.face F)) := by
 have hp2_0 : ∀ v : Fin n,z9 rot v (.face F) = 0 := fun v =>
  zC rot v (by omega)
 have hcf : qO rot (.face F) = ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
  have h2 : ∑ v : Fin n,cv rot v * z9 rot v (.face F) = 0 :=
   Finset.sum_eq_zero (fun v _ => by rw[hp2_0 v,mul_zero])
  rw[zv,h2,add_zero]
 have hcardF : (q2 rot F).card = 19 := by rw[zH,hF19]
 have hdart_tab : ∀ d ∈ q2 rot F,
   let L := q0 rot d.fst
   let w := cv rot d.fst * q5 rot d
   (L = [4,5,19] -> -(175 : ℚ) / 100000 <= w) /\
   (L ≠ [4,5,19] ->
    0 <= w /\
    ((q5 rot d ≠ 0 \/ 4 ∈ L \/ 5 ∈ L) -> (38 : ℚ) / 1000 <= w)) := by
  intro d hd
  have hd19 : _fz rot d = 19 := by rw[← qa,(q3 rot F d).mp hd,hF19]
  have h19mem : 19 ∈ q0 rot d.fst := (qu rot d.fst 19).mpr ⟨d,rfl,hd19⟩
  have ht := qE yD (qc d.fst)
  simp only[decide_eq_true h19mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,
   List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 19
    if q0 rot d.fst == [4,5,19] then qp (q0 rot d.fst) w 84 (-175) 100000
    else qp (q0 rot d.fst) w 84 0 1 &&
     (if w > 0 || (4 ∈ q0 rot d.fst) || (5 ∈ q0 rot d.fst)
      then qp (q0 rot d.fst) w 84 38 1000 else true)) = true := by
   cases qk rot d.fst <;> cases qf rot d.fst <;> simp_all
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 19 : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hd19];push_cast;ring
  refine ⟨?_,?_⟩
  .
   intro hA
   have hbeq : (q0 rot d.fst == [4,5,19]) = true := _bE.mpr hA
   simp only[hbeq,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hneA
   have hbeq : (q0 rot d.fst == [4,5,19]) = false := beq_eq_false_iff_ne.mpr hneA
   simp only[hbeq,Bool.false_eq_true,↓reduceIte,_bA] at hts
   refine ⟨?_,?_⟩
   .
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts.1
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro hcond
    have hts2 := hts.2
    split_ifs at hts2 with hc
    .
     have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts2
     rw[hw_eq];norm_num at this ⊢;exact this
    .
     exfalso;apply hc
     simp only[_bO,decide_eq_true_eq]
     rcases hcond with h1 | h2 | h3
     .
      left;left
      have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 19 ≠ 0 := by
       unfold q5 zk at h1;rw[hd19] at h1
       intro h;rw[h] at h1;simp at h1
      exact_mod_cast Nat.pos_of_ne_zero h0
     . left;right;exact h2
     . right;exact h3
 set Ad := (q2 rot F).filter (fun d => q0 rot d.fst = [4,5,19])
 set Bd := (q2 rot F).filter (fun d => q0 rot d.fst = [3,5,19])
 have hAB_disj : Disjoint Ad Bd := by
  rw[Finset.disjoint_left];intro d h1 h2
  have hA := (_mF.mp h1).2;have hB := (_mF.mp h2).2
  rw[hA] at hB;simp at hB
 let P5 : ℕ -> Prop := fun k => k = 5
 have hP5_disj : ∀ d ∈ q2 rot F,¬(P5 (_fz rot (rot d)) /\ P5 (_fz rot (rot.symm d))) := by
  intro d hd ⟨h1,h2⟩
  have hd19 : _fz rot d = 19 := by rw[← qa,(q3 rot F d).mp hd,hF19]
  have h19mem : 19 ∈ q0 rot d.fst := (qu rot d.fst 19).mpr ⟨d,rfl,hd19⟩
  have hst := qE jG (qc d.fst)
  simp only[decide_eq_true h19mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA,decide_eq_true_eq] at hst
  have hlen1 := hst.1
  have hcnt5 : 2 <= (q0 rot d.fst).count 5 := qt rot q7 q1 d h1 h2
  have hfilt : ((q0 rot d.fst).filter (fun k => k == 5)).length = (q0 rot d.fst).count 5 := by
   rw[List.count_eq_length_filter]
  omega
 have hAB_eq : Ad ∪ Bd =
   (q2 rot F).filter (fun d => P5 (_fz rot (rot d)) \/ P5 (_fz rot (rot.symm d))) := by
  ext d;simp only[_mV,_mF,Ad,Bd]
  constructor
  .
   rintro (⟨hdF,hL⟩ | ⟨hdF,hL⟩) <;> (
    refine ⟨hdF,?_⟩
    have hd19 : _fz rot d = 19 := by rw[← qa,(q3 rot F d).mp hdF,hF19]
    have hrot3 := qe rot q7 q1 hL
    rcases hrot3 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
    . omega
    . omega
    . right;exact h2
    . left;exact h1)
  .
   rintro ⟨hdF,hP⟩
   have hd19 : _fz rot d = 19 := by rw[← qa,(q3 rot F d).mp hdF,hF19]
   have h19mem : 19 ∈ q0 rot d.fst := (qu rot d.fst 19).mpr ⟨d,rfl,hd19⟩
   have h5mem : 5 ∈ q0 rot d.fst := by
    rcases hP with h1 | h2
    . rw[← h1];exact zz rot q1 d
    . rw[← h2];exact z3 rot q1 d
   have hst := qE jG (qc d.fst)
   simp only[decide_eq_true h19mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA] at hst
   have hAB' := hst.2;rw[if_pos h5mem] at hAB'
   simp only[_bO,_bE] at hAB'
   rcases hAB' with hA | hB
   . left;exact ⟨hdF,hA⟩
   . right;exact ⟨hdF,hB⟩
 have hAB_even : Even (Ad.card + Bd.card) := by
  rw[← Finset.card_union_of_disjoint hAB_disj,hAB_eq,zi rot F P5 hP5_disj]
  exact ⟨_,by ring⟩
 have hAB_le19 : Ad.card + Bd.card <= 19 := by
  rw[← Finset.card_union_of_disjoint hAB_disj,← hcardF]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
 have hAd_le18 : Ad.card <= 18 := by obtain ⟨k,hk⟩ := hAB_even;omega
 have hAd_sum : -(175 : ℚ) / 100000 * (Ad.card : ℚ) <=
   ∑ d ∈ Ad,cv rot d.fst * q5 rot d := by
  calc
   -(175 : ℚ) / 100000 * (Ad.card : ℚ)
    = ∑ _d ∈ Ad,(-(175 : ℚ) / 100000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
   _ <= ∑ d ∈ Ad,cv rot d.fst * q5 rot d :=
    Finset.sum_le_sum fun d hd => (hdart_tab d (_mF.mp hd).1).1 (_mF.mp hd).2
 have hnonAd_nn : ∀ d ∈ q2 rot F \ Ad,0 <= cv rot d.fst * q5 rot d := fun d hd => by
  obtain ⟨hdF,hdnotA⟩ := Finset.mem_sdiff.mp hd
  exact ((hdart_tab d hdF).2 (fun h => hdnotA (_mF.mpr ⟨hdF,h⟩))).1
 have hsplit : qO rot (.face F) =
   (∑ d ∈ Ad,cv rot d.fst * q5 rot d) +
   (∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d) := by
  rw[hcf,← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
 by_cases hA0 : Ad.card = 0
 .
  have hAd0 : Ad = ∅ := Finset.card_eq_zero.mp hA0
  have hsum_nn : 0 <= ∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d :=
   Finset.sum_nonneg hnonAd_nn
  have hnn : 0 <= qO rot (.face F) := by
   rw[hsplit];rw[hAd0,Finset.sum_empty,zero_add] at *;exact hsum_nn
  refine ⟨hnn,fun ⟨v,hv⟩ => ?_⟩
  have hex_d : ∃ d ∈ q2 rot F,q5 rot d ≠ 0 := by
   by_contra hall;push Not at hall
   apply hv;unfold z5;rw[hp2_0 v,add_zero];unfold zQ
   refine Finset.sum_eq_zero fun d hd => hall d ((q3 rot F d).mpr (_mF.mp hd).2)
  obtain ⟨d,hdF,hdne⟩ := hex_d
  have hd_sdiff : d ∈ q2 rot F \ Ad := by rw[hAd0];simp [hdF]
  have hneA : q0 rot d.fst ≠ [4,5,19] := fun h => by
   have : d ∈ Ad := _mF.mpr ⟨hdF,h⟩;rw[hAd0] at this;simp at this
  have hd_ge : (38 : ℚ) / 1000 <= cv rot d.fst * q5 rot d :=
   ((hdart_tab d hdF).2 hneA).2 (Or.inl hdne)
  have hge : (38 : ℚ) / 1000 <= qO rot (.face F) := by
   have hs := hd_ge.trans (Finset.single_le_sum hnonAd_nn hd_sdiff)
   rw[hsplit];rw[hAd0,Finset.sum_empty,zero_add] at *;exact hs
  linarith
 ·
  obtain ⟨d₀,hd₀⟩ := Finset.card_pos.mp (by omega : 0 < Ad.card)
  have hex_edge : ∃ e ∈ Ad,_fs rot e ∉ Ad := by
   by_contra hno;push Not at hno
   have hall : ∀ k : ℕ,(_fs rot)^[k] d₀ ∈ Ad := by
    intro k;induction k with
    | zero => simpa using hd₀
    | succ k ih => simpa[Function.iterate_succ_apply'] using hno _ ih
   have hsub_all : (Finset.range 19).image (fun k => (_fs rot)^[k] d₀) ⊆ Ad := by
    intro x hx;obtain ⟨k,_,rfl⟩ := _mI.mp hx;exact hall k
   have hd019 : _fz rot d₀ = 19 := by
    rw[← qa,(q3 rot F d₀).mp (_mF.mp hd₀).1,hF19]
   have hinj : Set.InjOn (fun k => (_fs rot)^[k] d₀) (Finset.range 19) := fun i hi j hj hij =>
    qB rot d₀ (by rw[hd019];exact _mR.mp hi)
     (by rw[hd019];exact _mR.mp hj) hij
   have hcard := Finset.card_le_card hsub_all
   rw[Finset.card_image_of_injOn hinj,Finset.card_range] at hcard;omega
  obtain ⟨e,heA,hfeNot⟩ := hex_edge
  have heF : e ∈ q2 rot F := (_mF.mp heA).1
  have he19 : _fz rot e = 19 := by rw[← qa,(q3 rot F e).mp heF,hF19]
  have hL : q0 rot e.fst = [4,5,19] := (_mF.mp heA).2
  have hrot3 := qe rot q7 q1 hL
  have h45 : _fz rot (rot e) = 4 \/ _fz rot (rot e) = 5 := by
   rcases hrot3 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩ <;> omega
  set w := _fs rot e
  have hwF : w ∈ q2 rot F := q9 rot F heF
  have hw_sdiff : w ∈ q2 rot F \ Ad := Finset.mem_sdiff.mpr ⟨hwF,hfeNot⟩
  have hw_neA : q0 rot w.fst ≠ [4,5,19] := fun h => hfeNot (_mF.mpr ⟨hwF,h⟩)
  have hw45 : 4 ∈ q0 rot w.fst \/ 5 ∈ q0 rot w.fst := by
   have hsz := q8 rot e
   rcases h45 with h4 | h5
   . left;rw[← h4,← hsz];exact z3 rot q1 w
   . right;rw[← h5,← hsz];exact z3 rot q1 w
  have hw_ge : (38 : ℚ) / 1000 <= cv rot w.fst * q5 rot w :=
   ((hdart_tab w hwF).2 hw_neA).2 (Or.inr hw45)
  have hAQ : (Ad.card : ℚ) <= 18 := by exact_mod_cast hAd_le18
  have hsum_ge : (38 : ℚ) / 1000 <= ∑ x ∈ q2 rot F \ Ad,cv rot x.fst * q5 rot x :=
   hw_ge.trans (Finset.single_le_sum hnonAd_nn hw_sdiff)
  have hge : (65 : ℚ) / 10000 <= qO rot (.face F) := by rw[hsplit];linarith
  exact ⟨by linarith,fun _ => hge⟩
lemma qH (rot : _P G)
  (q1 : _HR rot)
  {d : G.Dart} (hdeg : (q0 rot d.fst).length = 3) :
  rot (rot d) = rot.symm d := by
 have hcyc := zx rot q1 d
 rw[← zq,hdeg] at hcyc
 calc
  rot (rot d) = rot.symm (rot (rot (rot d))) := (qD rot _).symm
  _ = rot.symm d := congrArg rot.symm hcyc
lemma qG (rot : _P G)
  (q1 : _HR rot)
  {d : G.Dart} (hdeg : (q0 rot d.fst).length = 3) :
  rot.symm (rot.symm d) = rot d := by
 have h := qH rot q1 hdeg
 calc
  rot.symm (rot.symm d) = rot.symm (rot (rot d)) := by rw[← h]
  _ = rot d := qD rot (rot d)
lemma qF (rot : _P G) {v : Fin n} {k : ℕ}
  (hcnt : (q0 rot v).count k = 1) {d₁ d₂ : G.Dart}
  (h1f : d₁.fst = v) (h2f : d₂.fst = v)
  (h1s : _fz rot d₁ = k) (h2s : _fz rot d₂ = k) : d₁ = d₂ := by
 obtain ⟨d₀,_,_,huniq⟩ := qm rot v k hcnt
 have hm1 : d₁ ∈ (qd G v).filter (fun e => _fz rot e = k) :=
  _mF.mpr ⟨(q6 v d₁).mpr h1f,h1s⟩
 have hm2 : d₂ ∈ (qd G v).filter (fun e => _fz rot e = k) :=
  _mF.mpr ⟨(q6 v d₂).mpr h2f,h2s⟩
 rw[huniq] at hm1 hm2
 exact (_mS.mp hm1).trans (_mS.mp hm2).symm
lemma w1 (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {d : G.Dart} (hd13 : _fz rot d = 13) (hrot11 : _fz rot (rot d) = 11)
  (hL1 : q0 rot d.fst = [3,11,13])
  (hL2 : q0 rot (_fs rot d).fst = [3,11,13]) :
  (qk rot d.fst = true ↔ w8 rot d.fst /\ w8 rot (_fs rot d).fst) /\
  (qk rot (_fs rot d).fst = true ↔
   w8 rot d.fst /\ w8 rot (_fs rot d).fst) := by
 set w := _fs rot d
 have hw_fst : w.fst = d.snd := qS rot q1 d
 have hw13 : _fz rot w = 13 := by rw[qo,hd13]
 have hrots1_3 : _fz rot (rot.symm d) = 3 := by
  have hr := qe rot q7 q1 hL1
  rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
 have hrots2_11 : _fz rot (rot.symm w) = 11 := by
  rw[q8,hrot11]
 have hrot2_3 : _fz rot (rot w) = 3 := by
  have hr := qe rot q7 q1 hL2
  rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
 have hd_deg : (q0 rot d.fst).length = 3 := by rw[hL1];rfl
 have hw_deg : (q0 rot w.fst).length = 3 := by rw[hL2];rfl
 constructor
 .
  unfold qk
  rw[decide_eq_true_eq]
  constructor
  .
   rintro ⟨_,ho1,e,he_mem,he1,he2,ho2⟩
   refine ⟨ho1,?_⟩
   have hef : e.fst = d.fst := (q6 _ _).mp he_mem
   have he_eq : e = d := by
    rcases he1 with hs11 | hs13
    .
     have he_rot : e = rot d := qF rot (by rw[hL1];decide)
      hef (qx rot q1 d) hs11 hrot11
     subst he_rot
     rw[qH rot q1 hd_deg,hrots1_3] at he2;omega
    . exact qF rot (by rw[hL1];decide) hef rfl hs13 hd13
   subst he_eq;rwa[hw_fst]
  .
   rintro ⟨ho1,ho2⟩
   refine ⟨hL1,ho1,d,(q6 _ _).mpr rfl,Or.inr hd13,Or.inl hrot11,?_⟩
   rwa[← hw_fst]
 .
  unfold qk
  rw[decide_eq_true_eq]
  constructor
  .
   rintro ⟨_,ho2,e,he_mem,he1,he2,ho1⟩
   refine ⟨?_,ho2⟩
   have hef : e.fst = w.fst := (q6 _ _).mp he_mem
   have he_eq : e = rot.symm w := by
    rcases he1 with hs11 | hs13
    . exact qF rot (by rw[hL2];decide) hef (qg rot q1 w) hs11 hrots2_11
    .
     have he_w : e = w := qF rot (by rw[hL2];decide) hef rfl hs13 hw13
     subst he_w;rw[hrot2_3] at he2;omega
   subst he_eq
   have hsnd : (rot.symm w).snd = d.fst := by rw[qz];rfl
   rwa[hsnd] at ho1
  .
   rintro ⟨ho1,ho2⟩
   refine ⟨hL2,ho2,rot.symm w,(q6 _ _).mpr (qg rot q1 w),
    Or.inl hrots2_11,Or.inr (by rw[qs];exact hw13),?_⟩
   rw[qz];exact ho1
lemma zu (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {d₀ : G.Dart} (hd0_13 : _fz rot d₀ = 13)
  (h11_0 : _fz rot (rot d₀) = 11)
  (h3_1 : _fz rot (rot (_fs rot d₀)) = 3)
  (h11_2 : _fz rot (rot ((_fs rot)^[2] d₀)) = 11)
  (h3_3 : _fz rot (rot ((_fs rot)^[3] d₀)) = 3)
  (h11_4 : _fz rot (rot ((_fs rot)^[4] d₀)) = 11)
  (hL1 : q0 rot (_fs rot d₀).fst = [3,11,13])
  (hL2 : q0 rot ((_fs rot)^[2] d₀).fst = [3,11,13])
  (hL3 : q0 rot ((_fs rot)^[3] d₀).fst = [3,11,13])
  (hL4 : q0 rot ((_fs rot)^[4] d₀).fst = [3,11,13]) :
  qk rot ((_fs rot)^[2] d₀).fst = true /\
  qk rot ((_fs rot)^[3] d₀).fst = true := by
 set f := _fs rot
 set d₁ := f d₀;set d₂ := f d₁;set d₃ := f d₂;set d₄ := f d₃
 have h11_2' : _fz rot (rot d₂) = 11 := h11_2
 have h3_3' : _fz rot (rot d₃) = 3 := h3_3
 have h11_4' : _fz rot (rot d₄) = 11 := h11_4
 have hd2_13 : _fz rot d₂ = 13 := by simp only[d₂,d₁,f,qo,hd0_13]
 have ho2 : w8 rot d₂.fst := by
  refine ⟨d₁.symm,(q6 _ _).mpr (qS rot q1 d₁).symm,
   by rw[← qh];exact h3_1,?_⟩
  unfold qM
  have hfs : _fs rot d₁.symm = rot d₁ := by
   change rot d₁.symm.symm = rot d₁;rw[SimpleGraph.Dart.symm_symm]
  rw[hfs,qa,← qh,
   qH rot q1 (by rw[hL1];rfl),
   q8,h11_0]
 have ho3 : w8 rot d₃.fst := by
  refine ⟨rot d₃,(q6 _ _).mpr (qx rot q1 d₃),h3_3',?_⟩
  unfold qM
  have hcyc : _fs rot (_fs rot (rot d₃)) = d₃.symm := by
   have hsz : _fz rot d₃.symm = 3 := by rw[← qh];exact h3_3'
   have h3 := qq rot d₃.symm
   rw[hsz] at h3
   have hfs : _fs rot d₃.symm = rot d₃ := by
    change rot d₃.symm.symm = rot d₃;rw[SimpleGraph.Dart.symm_symm]
   simpa[Function.iterate_succ_apply,hfs] using h3
  have hsym : (_fs rot (rot d₃)).symm = rot.symm d₃.symm := by
   rw[← qz rot (_fs rot (rot d₃)),hcyc]
  rw[hsym,qa]
  have hd3s : d₃.symm = rot.symm d₄ := (qz rot d₃).symm
  have hL4' : q0 rot d₄.fst = [3,11,13] := hL4
  rw[hd3s,qG rot q1 (by rw[hL4'];rfl),h11_4']
 have hiff := w1 rot q7 q1 hd2_13 h11_2' hL2 hL3
 exact ⟨hiff.1.mpr ⟨ho2,ho3⟩,hiff.2.mpr ⟨ho2,ho3⟩⟩
lemma yB (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF13 : q4 rot F = 13) :
  0 <= qO rot (.face F) /\
  ((∃ v : Fin n,z5 rot v (.face F) ≠ 0) -> (3 : ℚ) / 100000 <= qO rot (.face F)) := by
 have hp2_0 : ∀ v : Fin n,z9 rot v (.face F) = 0 := fun v =>
  zC rot v (by omega)
 have hcf : qO rot (.face F) = ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
  have h2 : ∑ v : Fin n,cv rot v * z9 rot v (.face F) = 0 :=
   Finset.sum_eq_zero (fun v _ => by rw[hp2_0 v,mul_zero])
  rw[zv,h2,add_zero]
 have hcardF : (q2 rot F).card = 13 := by rw[zH,hF13]
 have hdart_tab : ∀ d ∈ q2 rot F,
   let L := q0 rot d.fst
   let w := cv rot d.fst * q5 rot d
   (L = [3,11,13] -> qk rot d.fst = false -> -(721 : ℚ) / 100000 <= w) /\
   (L = [3,11,13] -> qk rot d.fst = true -> -(481 : ℚ) / 100000 <= w) /\
   (wc L = true -> (6735 : ℚ) / 100000 <= w) /\
   (L ≠ [3,11,13] -> wc L = false -> w = 0) := by
  intro d hd
  have hd13 : _fz rot d = 13 := by rw[← qa,(q3 rot F d).mp hd,hF13]
  have h13mem : 13 ∈ q0 rot d.fst := (qu rot d.fst 13).mpr ⟨d,rfl,hd13⟩
  have ht := qE yE (qc d.fst)
  simp only[decide_eq_true h13mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,
   List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 13
    if q0 rot d.fst == [3,11,13] then
     if qk rot d.fst then qp (q0 rot d.fst) w 84 (-481) 100000
     else qp (q0 rot d.fst) w 84 (-721) 100000
    else if wc (q0 rot d.fst) then qp (q0 rot d.fst) w 84 6735 100000
    else w == 0) = true := by
   cases qk rot d.fst <;> cases qf rot d.fst <;> simp_all
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 13 : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hd13];push_cast;ring
  refine ⟨?_,?_,?_,?_⟩
  .
   intro hL hbf
   have hbeq : (q0 rot d.fst == [3,11,13]) = true := _bE.mpr hL
   simp only[hbeq,hbf,Bool.false_eq_true,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq,hbf];norm_num at this ⊢;exact this
  .
   intro hL hbt
   have hbeq : (q0 rot d.fst == [3,11,13]) = true := _bE.mpr hL
   simp only[hbeq,hbt,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq,hbt];norm_num at this ⊢;exact this
  .
   intro hC
   have hne : (q0 rot d.fst == [3,11,13]) = false := by
    unfold wc at hC;simp only[_bO,_bE] at hC
    rcases hC with ((h | h) | h) | h <;> simp [h]
   simp only[hne,hC,Bool.false_eq_true,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hne hCf
   have hbeq : (q0 rot d.fst == [3,11,13]) = false := beq_eq_false_iff_ne.mpr hne
   simp only[hbeq,hCf,Bool.false_eq_true,↓reduceIte,_bE] at hts
   rw[hw_eq,hts];simp
 set Ad := (q2 rot F).filter (fun d => q0 rot d.fst = [3,11,13] /\ qk rot d.fst = false)
 set Bd := (q2 rot F).filter (fun d => q0 rot d.fst = [3,11,13] /\ qk rot d.fst = true)
 set Cd := (q2 rot F).filter (fun d => wc (q0 rot d.fst) = true)
 set S := (q2 rot F).filter (fun d => q0 rot d.fst = [3,11,13])
 have hAB_disj : Disjoint Ad Bd := by
  rw[Finset.disjoint_left];intro d h1 h2
  have := (_mF.mp h1).2.2;have := (_mF.mp h2).2.2;simp_all
 have hS_eq : S = Ad ∪ Bd := by
  ext d;simp only[S,Ad,Bd,_mV,_mF]
  constructor
  .
   rintro ⟨hdF,hL⟩;cases hb : qk rot d.fst
   . left;exact ⟨hdF,hL,rfl⟩
   . right;exact ⟨hdF,hL,rfl⟩
  . rintro (⟨hdF,hL,_⟩ | ⟨hdF,hL,_⟩) <;> exact ⟨hdF,hL⟩
 have hS_card : S.card = Ad.card + Bd.card := by rw[hS_eq,Finset.card_union_of_disjoint hAB_disj]
 have hSC_disj : Disjoint S Cd := by
  rw[Finset.disjoint_left];intro d h1 h2
  have hL := (_mF.mp h1).2
  have hC := (_mF.mp h2).2
  unfold wc at hC;rw[hL] at hC;simp at hC
 have hcf_lb : -(721 : ℚ) / 100000 * (Ad.card : ℚ) + -(481 : ℚ) / 100000 * (Bd.card : ℚ) +
   (6735 : ℚ) / 100000 * (Cd.card : ℚ) <= qO rot (.face F) := by
  have hsub : S ∪ Cd ⊆ q2 rot F :=
   Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hrest0 : ∀ d ∈ q2 rot F \ (S ∪ Cd),cv rot d.fst * q5 rot d = 0 := by
   intro d hd
   obtain ⟨hdF,hnot⟩ := Finset.mem_sdiff.mp hd
   have hne : q0 rot d.fst ≠ [3,11,13] := fun h => hnot (Finset.mem_union_left _ (_mF.mpr ⟨hdF,h⟩))
   have hCf : wc (q0 rot d.fst) = false := by
    cases h : wc (q0 rot d.fst);· rfl
    . exact absurd (Finset.mem_union_right _ (_mF.mpr ⟨hdF,h⟩)) hnot
   exact (hdart_tab d hdF).2.2.2 hne hCf
  rw[hcf,← Finset.union_sdiff_of_subset hsub,Finset.sum_union Finset.disjoint_sdiff,
   Finset.sum_eq_zero hrest0,add_zero,Finset.sum_union hSC_disj,hS_eq,Finset.sum_union hAB_disj]
  have hA_lb : -(721 : ℚ) / 100000 * (Ad.card : ℚ) <= ∑ d ∈ Ad,cv rot d.fst * q5 rot d := by
   calc
    -(721 : ℚ) / 100000 * (Ad.card : ℚ) = ∑ _d ∈ Ad,(-(721 : ℚ) / 100000) := by
      rw[Finset.sum_const,nsmul_eq_mul];ring
    _ <= _ := Finset.sum_le_sum fun d hd =>
      (hdart_tab d (_mF.mp hd).1).1 (_mF.mp hd).2.1 (_mF.mp hd).2.2
  have hB_lb : -(481 : ℚ) / 100000 * (Bd.card : ℚ) <= ∑ d ∈ Bd,cv rot d.fst * q5 rot d := by
   calc
    -(481 : ℚ) / 100000 * (Bd.card : ℚ) = ∑ _d ∈ Bd,(-(481 : ℚ) / 100000) := by
      rw[Finset.sum_const,nsmul_eq_mul];ring
    _ <= _ := Finset.sum_le_sum fun d hd =>
      (hdart_tab d (_mF.mp hd).1).2.1 (_mF.mp hd).2.1 (_mF.mp hd).2.2
  have hC_lb : (6735 : ℚ) / 100000 * (Cd.card : ℚ) <= ∑ d ∈ Cd,cv rot d.fst * q5 rot d := by
   calc
    (6735 : ℚ) / 100000 * (Cd.card : ℚ) = ∑ _d ∈ Cd,((6735 : ℚ) / 100000) := by
      rw[Finset.sum_const,nsmul_eq_mul];ring
    _ <= _ := Finset.sum_le_sum fun d hd =>
      (hdart_tab d (_mF.mp hd).1).2.2.1 (_mF.mp hd).2
  linarith
 let P11 : ℕ -> Prop := fun k => k = 11
 have hP11_disj : ∀ d ∈ q2 rot F,¬(P11 (_fz rot (rot d)) /\ P11 (_fz rot (rot.symm d))) := by
  intro d hd ⟨h1,h2⟩
  have hd13 : _fz rot d = 13 := by rw[← qa,(q3 rot F d).mp hd,hF13]
  have h13mem : 13 ∈ q0 rot d.fst := (qu rot d.fst 13).mpr ⟨d,rfl,hd13⟩
  have hst := qE wN (qc d.fst)
  simp only[decide_eq_true h13mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA,decide_eq_true_eq] at hst
  have hcnt11 := qt rot q7 q1 d h1 h2
  have hfilt : ((q0 rot d.fst).filter (fun k => k == 11)).length = (q0 rot d.fst).count 11 :=
   (List.count_eq_length_filter ..).symm
  have hlen1 := hst.1.1.1
  omega
 have hS_filt : S = (q2 rot F).filter (fun d => P11 (_fz rot (rot d)) \/ P11 (_fz rot (rot.symm d))) := by
  ext d;simp only[S,_mF]
  constructor
  .
   rintro ⟨hdF,hL⟩
   refine ⟨hdF,?_⟩
   have hd13 : _fz rot d = 13 := by rw[← qa,(q3 rot F d).mp hdF,hF13]
   have hr := qe rot q7 q1 hL
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
   . omega
   . omega
   . right;exact h2
   . left;exact h1
  .
   rintro ⟨hdF,hP⟩
   refine ⟨hdF,?_⟩
   have hd13 : _fz rot d = 13 := by rw[← qa,(q3 rot F d).mp hdF,hF13]
   have h13mem : 13 ∈ q0 rot d.fst := (qu rot d.fst 13).mpr ⟨d,rfl,hd13⟩
   have h11mem : 11 ∈ q0 rot d.fst := by
    rcases hP with h1 | h2
    . rw[← h1];exact zz rot q1 d
    . rw[← h2];exact z3 rot q1 d
   have hst := qE wN (qc d.fst)
   simp only[decide_eq_true h13mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA] at hst
   have h := hst.1.1.2;rw[if_pos h11mem] at h;simpa using h
 have hS_even : Even S.card := by
  rw[hS_filt,zi rot F P11 hP11_disj];exact ⟨_,by ring⟩
 have hS_le12 : S.card <= 12 := by
  have hle13 : S.card <= 13 := by rw[← hcardF];exact Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨k,hk⟩ := hS_even;omega
 have hB_even : Even Bd.card := by
  set M := (q2 rot F).filter (fun d => _fz rot (rot d) = 11 /\ qk rot d.fst = true)
  have himg : M.image (_fs rot) =
    (q2 rot F).filter (fun d => _fz rot (rot.symm d) = 11 /\ qk rot d.fst = true) := by
   ext d;simp only[_mI,_mF,M]
   constructor
   .
    rintro ⟨e,⟨heF,he11,heB⟩,rfl⟩
    have he13 : _fz rot e = 13 := by rw[← qa,(q3 rot F e).mp heF,hF13]
    have hfeF := q9 rot F heF
    have heS : e ∈ S := by rw[hS_filt];exact _mF.mpr ⟨heF,Or.inl he11⟩
    have hfeS : _fs rot e ∈ S := by
     rw[hS_filt];exact _mF.mpr ⟨hfeF,Or.inr (by rw[q8];exact he11)⟩
    have hiff := w1 rot q7 q1 he13 he11
     (_mF.mp heS).2 (_mF.mp hfeS).2
    refine ⟨hfeF,by rw[q8];exact he11,hiff.2.mpr (hiff.1.mp heB)⟩
   .
    rintro ⟨hdF,hd11,hdB⟩
    set e := (_fs rot).symm d
    have heF : e ∈ q2 rot F := qn rot F hdF
    have hfe : _fs rot e = d := qs (_fs rot) d
    have he13 : _fz rot e = 13 := by rw[← qa,(q3 rot F e).mp heF,hF13]
    have he11 : _fz rot (rot e) = 11 := by rw[← q8,hfe];exact hd11
    have heS : e ∈ S := by rw[hS_filt];exact _mF.mpr ⟨heF,Or.inl he11⟩
    have hdS : d ∈ S := by rw[hS_filt];exact _mF.mpr ⟨hdF,Or.inr hd11⟩
    have hiff := w1 rot q7 q1 he13 he11
     (_mF.mp heS).2 (by rw[hfe];exact (_mF.mp hdS).2)
    refine ⟨e,⟨heF,he11,hiff.1.mpr (hiff.2.mp (by rw[hfe];exact hdB))⟩,hfe⟩
  have hB_eq : Bd = M ∪ M.image (_fs rot) := by
   rw[himg];ext d;simp only[Bd,M,_mV,_mF]
   constructor
   .
    rintro ⟨hdF,hL,hB⟩
    have hdS : d ∈ S := _mF.mpr ⟨hdF,hL⟩
    rw[hS_filt] at hdS
    rcases (_mF.mp hdS).2 with h1 | h2
    . left;exact ⟨hdF,h1,hB⟩
    . right;exact ⟨hdF,h2,hB⟩
   .
    rintro (⟨hdF,h1,hB⟩ | ⟨hdF,h2,hB⟩)
    .
     have hdS : d ∈ S := by rw[hS_filt];exact _mF.mpr ⟨hdF,Or.inl h1⟩
     exact ⟨hdF,(_mF.mp hdS).2,hB⟩
    .
     have hdS : d ∈ S := by rw[hS_filt];exact _mF.mpr ⟨hdF,Or.inr h2⟩
     exact ⟨hdF,(_mF.mp hdS).2,hB⟩
  have hdisj : Disjoint M (M.image (_fs rot)) := by
   rw[himg,Finset.disjoint_left];intro d h1 h2
   exact hP11_disj d (_mF.mp h1).1 ⟨(_mF.mp h1).2.1,(_mF.mp h2).2.1⟩
  rw[hB_eq,Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective M (_fs rot).injective]
  exact ⟨M.card,by ring⟩
 have hC_pos : 1 <= Cd.card := by
  by_contra hC0
  have hCd_empty : Cd = ∅ := Finset.card_eq_zero.mp (by omega)
  let P511 : ℕ -> Prop := fun k => 5 <= k /\ k <= 11
  have hP511_info : ∀ d ∈ q2 rot F,
    ¬(P511 (_fz rot (rot d)) /\ P511 (_fz rot (rot.symm d))) /\
    (P511 (_fz rot (rot d)) \/ P511 (_fz rot (rot.symm d))) := by
   intro d hdF
   have hd13 : _fz rot d = 13 := by rw[← qa,(q3 rot F d).mp hdF,hF13]
   have h13mem : 13 ∈ q0 rot d.fst := (qu rot d.fst 13).mpr ⟨d,rfl,hd13⟩
   have hCf : wc (q0 rot d.fst) = false := by
    cases h : wc (q0 rot d.fst);· rfl
    . exfalso;have : d ∈ Cd := _mF.mpr ⟨hdF,h⟩;rw[hCd_empty] at this;simp at this
   have hst := qE wN (qc d.fst)
   simp only[decide_eq_true h13mem,hCf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
    _bA,decide_eq_true_eq] at hst
   obtain ⟨⟨hlen3,hcnt511⟩,hcnt34⟩ := hst.2
   cases hL : q0 rot d.fst with
   | nil => simp [hL] at hlen3
   | cons a L1 =>
    cases L1 with
    | nil => simp [hL] at hlen3
    | cons b L2 =>
     cases L2 with
     | nil => simp [hL] at hlen3
     | cons c L3 =>
      cases L3 with
      | nil =>
       rw[hL] at hcnt511 hcnt34
       have hrot3 := qe rot q7 q1 hL
       have h1 : ∀ x y : ℕ,(List.filter (fun k => decide (5 <= k /\ k <= 11)) [x,y,13]).length = 1 ->
         ¬(P511 x /\ P511 y) /\ (P511 x \/ P511 y) := by
        intro x y hf1
        have h13_f : decide (5 <= 13 /\ 13 <= 11) = false := by decide
        simp only[List.filter_cons,List.filter_nil,h13_f] at hf1
        by_cases hPx : P511 x <;> by_cases hPy : P511 y
        . rw[decide_eq_true hPx,decide_eq_true hPy] at hf1;simp at hf1
        . exact ⟨fun h => hPy h.2,Or.inl hPx⟩
        . exact ⟨fun h => hPx h.1,Or.inr hPy⟩
        . rw[decide_eq_false hPx,decide_eq_false hPy] at hf1;simp at hf1
       have hperm : [a,b,c].Perm [_fz rot (rot d),_fz rot (rot.symm d),13] := by
        rcases hrot3 with ⟨h0,⟨h1',h2'⟩ | ⟨h1',h2'⟩⟩ | ⟨h0,⟨h1',h2'⟩ | ⟨h1',h2'⟩⟩ | ⟨h0,⟨h1',h2'⟩ | ⟨h1',h2'⟩⟩ <;>
         (rw[← h0,hd13,← h1',← h2',List.perm_iff_count];intro k;simp only[List.count_cons,List.count_nil];try omega)
       have hf1' : (List.filter (fun k => decide (5 <= k /\ k <= 11))
         [_fz rot (rot d),_fz rot (rot.symm d),13]).length = 1 := by
        rw[← (hperm.filter _).length_eq];exact hcnt511
       exact h1 _ _ hf1'
      | cons _ _ => simp [hL] at hlen3
  have hall : (q2 rot F).filter (fun d => P511 (_fz rot (rot d)) \/ P511 (_fz rot (rot.symm d))) =
    q2 rot F := by
   ext d;simp only[_mF,and_iff_left_iff_imp]
   intro hdF;exact (hP511_info d hdF).2
  have heven := zi rot F P511 (fun d hdF => (hP511_info d hdF).1)
  rw[hall,hcardF] at heven;omega
 have hS_step : ∀ e ∈ S,(_fz rot (rot e) = 11 -> _fz rot (rot (_fs rot e)) = 3) /\
   (_fz rot (rot e) = 3 -> _fs rot e ∈ S -> _fz rot (rot (_fs rot e)) = 11) := by
  intro e heS
  obtain ⟨heF,hLe⟩ := _mF.mp heS
  have he13 : _fz rot e = 13 := by rw[← qa,(q3 rot F e).mp heF,hF13]
  constructor
  .
   intro h11
   have hfeF := q9 rot F heF
   have hfe13 : _fz rot (_fs rot e) = 13 := by rw[qo,he13]
   have hfeS : _fs rot e ∈ S := by
    rw[hS_filt];exact _mF.mpr ⟨hfeF,Or.inr (by rw[q8,h11])⟩
   have hLfe := (_mF.mp hfeS).2
   have hrots : _fz rot (rot.symm (_fs rot e)) = 11 := by rw[q8,h11]
   have hr := qe rot q7 q1 hLfe
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
  .
   intro h3 hfeS
   have hfe13 : _fz rot (_fs rot e) = 13 := by rw[qo,he13]
   have hLfe := (_mF.mp hfeS).2
   have hrots : _fz rot (rot.symm (_fs rot e)) = 3 := by rw[q8,h3]
   have hr := qe rot q7 q1 hLfe
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
 have h5_consec_beta : ∀ d₀ : G.Dart,(∀ k < 5,(_fs rot)^[k] d₀ ∈ S) -> Bd.Nonempty := by
  intro d₀ h5
  have h0S : d₀ ∈ S := h5 0 (by omega)
  have h1S : _fs rot d₀ ∈ S := h5 1 (by omega)
  have h2S : (_fs rot)^[2] d₀ ∈ S := h5 2 (by omega)
  have h3S : (_fs rot)^[3] d₀ ∈ S := h5 3 (by omega)
  have h4S : (_fs rot)^[4] d₀ ∈ S := h5 4 (by omega)
  have h0F : d₀ ∈ q2 rot F := (_mF.mp h0S).1
  have hd0_13 : _fz rot d₀ = 13 := by rw[← qa,(q3 rot F d₀).mp h0F,hF13]
  have h0L := (_mF.mp h0S).2
  have h0_cases : _fz rot (rot d₀) = 11 \/ _fz rot (rot d₀) = 3 := by
   have hr := qe rot q7 q1 h0L
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩ <;> omega
  rcases h0_cases with h11_0 | h3_0
  .
   have h3_1 := (hS_step d₀ h0S).1 h11_0
   have h11_2 := (hS_step _ h1S).2 h3_1 h2S
   have h3_3 := (hS_step _ h2S).1 h11_2
   have h11_4 := (hS_step _ h3S).2 h3_3 h4S
   have hB := (zu rot q7 q1 hd0_13 h11_0 h3_1 h11_2 h3_3 h11_4
    (_mF.mp h1S).2 (_mF.mp h2S).2
    (_mF.mp h3S).2 (_mF.mp h4S).2).1
   exact ⟨(_fs rot)^[2] d₀,_mF.mpr ⟨(_mF.mp h2S).1,(_mF.mp h2S).2,hB⟩⟩
  .
   set dm := (_fs rot).symm d₀
   have hfdm : _fs rot dm = d₀ := qs (_fs rot) d₀
   have hdmF : dm ∈ q2 rot F := qn rot F h0F
   have hdm13 : _fz rot dm = 13 := by rw[← qa,(q3 rot F dm).mp hdmF,hF13]
   have hrots0 : _fz rot (rot.symm d₀) = 11 := by
    have hr := qe rot q7 q1 h0L
    rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
   have h11_m : _fz rot (rot dm) = 11 := by rw[← q8,hfdm];exact hrots0
   have h11_1 := (hS_step d₀ h0S).2 h3_0 h1S
   have h3_2 := (hS_step _ h1S).1 h11_1
   have h11_3 := (hS_step _ h2S).2 h3_2 h3S
   have hB := (zu rot q7 q1 (d₀ := dm) hdm13 h11_m
    (by rw[hfdm];exact h3_0)
    (by change _fz rot (rot (_fs rot (_fs rot dm))) = 11;rw[hfdm];exact h11_1)
    (by change _fz rot (rot (_fs rot (_fs rot (_fs rot dm)))) = 3;rw[hfdm];exact h3_2)
    (by change _fz rot (rot (_fs rot (_fs rot (_fs rot (_fs rot dm))))) = 11;rw[hfdm];exact h11_3)
    (by rw[hfdm];exact (_mF.mp h0S).2)
    (by change q0 rot (_fs rot (_fs rot dm)).fst = _;rw[hfdm];exact (_mF.mp h1S).2)
    (by change q0 rot (_fs rot (_fs rot (_fs rot dm))).fst = _;rw[hfdm];exact (_mF.mp h2S).2)
    (by change q0 rot (_fs rot (_fs rot (_fs rot (_fs rot dm)))).fst = _;rw[hfdm];exact (_mF.mp h3S).2)).1
   have hmem : (_fs rot)^[2] dm = _fs rot d₀ := by
    change _fs rot (_fs rot dm) = _;rw[hfdm]
   rw[hmem] at hB
   exact ⟨_fs rot d₀,_mF.mpr ⟨(_mF.mp h1S).1,(_mF.mp h1S).2,hB⟩⟩
 have hge : (3 : ℚ) / 100000 <= qO rot (.face F) := by
  have hCQ : (1 : ℚ) <= (Cd.card : ℚ) := by exact_mod_cast hC_pos
  have hB_nn : (0 : ℚ) <= (Bd.card : ℚ) := by positivity
  by_cases hS8 : S.card <= 8
  .
   have hAQ : (Ad.card : ℚ) + (Bd.card : ℚ) <= 8 := by exact_mod_cast (show Ad.card + Bd.card <= 8 by omega)
   linarith
  .
   have hS1012 : S.card = 10 \/ S.card = 12 := by obtain ⟨k,hk⟩ := hS_even;omega
   rcases hS1012 with hS10 | hS12
   .
    by_cases hB2 : 2 <= Bd.card
    .
     have hBQ : (2 : ℚ) <= (Bd.card : ℚ) := by exact_mod_cast hB2
     have hABQ : (Ad.card : ℚ) + (Bd.card : ℚ) = 10 := by exact_mod_cast (show Ad.card + Bd.card = 10 by omega)
     linarith
    ·
     have hB0 : Bd.card = 0 := by obtain ⟨k,hk⟩ := hB_even;omega
     have hBd0 : Bd = ∅ := Finset.card_eq_zero.mp hB0
     have hS_sub : S ⊆ q2 rot F := Finset.filter_subset _ _
     have hcomp3 : (q2 rot F \ S).card = 3 := by
      have := Finset.card_sdiff_add_card_eq_card hS_sub;omega
     have hno_adj : ∀ u ∈ q2 rot F \ S,_fs rot u ∈ S := by
      intro u hu
      by_contra hfu
      obtain ⟨huF,hunotS⟩ := Finset.mem_sdiff.mp hu
      have hu13 : _fz rot u = 13 := by rw[← qa,(q3 rot F u).mp huF,hF13]
      have hfu_mem : _fs rot u ∈ q2 rot F \ S :=
       Finset.mem_sdiff.mpr ⟨q9 rot F huF,hfu⟩
      have hne_uf : u ≠ _fs rot u := by
       intro h
       have := qB rot u (i := 0) (j := 1) (by omega) (by omega) (by simpa using h)
       omega
      have hcard_rem : ((q2 rot F \ S) \ {u,_fs rot u}).card = 1 := by
       have hsub2 : ({u,_fs rot u} : Finset G.Dart) ⊆ q2 rot F \ S := by
        intro x hx;simp only[_mN,_mS] at hx
        rcases hx with rfl | rfl <;> assumption
       have := Finset.card_sdiff_add_card_eq_card hsub2
       rw[Finset.card_pair hne_uf] at this;omega
      obtain ⟨v,hv_uniq⟩ := Finset.card_eq_one.mp hcard_rem
      have hv_mem : v ∈ (q2 rot F \ S) \ {u,_fs rot u} := by rw[hv_uniq];simp
      have hvF : v ∈ q2 rot F := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv_mem).1).1
      have hsame : (_fs rot).SameCycle u v :=
       (wF rot u v).mp (((q3 rot F u).mp huF).trans ((q3 rot F v).mp hvF).symm)
      obtain ⟨j,hj_lt,hj_eq⟩ : ∃ j < 13,(_fs rot)^[j] u = v := by
       obtain ⟨k,hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsame
       refine ⟨k % 13,Nat.mod_lt _ (by omega),?_⟩
       have hper : Function.Periodic (fun m => (_fs rot)^[m] u) 13 := fun m => by
        dsimp only;rw[Function.iterate_add_apply,← hu13,qq]
       have hmod : (_fs rot)^[k % 13] u = (_fs rot)^[k] u := by
        have := hper.map_mod_nat k;simpa using this
       rw[hmod];simpa[Equiv.Perm.coe_pow] using hk
      have hj2 : 2 <= j := by
       by_contra hlt
       have hnot2 := (Finset.mem_sdiff.mp hv_mem).2
       simp only[_mN,_mS,not_or] at hnot2
       rcases (show j = 0 \/ j = 1 by omega) with rfl | rfl
       . exact hnot2.1 (by simpa using hj_eq.symm)
       . exact hnot2.2 (by simpa using hj_eq.symm)
      have hmemS_of_ne : ∀ m,2 <= m -> m < 13 -> m ≠ j -> (_fs rot)^[m] u ∈ S := by
       intro m hm2 hm13 hmj
       by_contra hnotS
       have hmF : (_fs rot)^[m] u ∈ q2 rot F := by
        rw[q3,zg,(q3 rot F u).mp huF]
       have hm_ne_u : (_fs rot)^[m] u ≠ u := fun h => by
        have := qB rot u (i := m) (j := 0) (by omega) (by omega) (by simpa using h);omega
       have hm_ne_fu : (_fs rot)^[m] u ≠ _fs rot u := fun h => by
        have := qB rot u (i := m) (j := 1) (by omega) (by omega) (by simpa using h);omega
       have hm_rem : (_fs rot)^[m] u ∈ (q2 rot F \ S) \ {u,_fs rot u} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmF,hnotS⟩,by simp [hm_ne_u,hm_ne_fu]⟩
       rw[hv_uniq] at hm_rem
       have heq_v : (_fs rot)^[m] u = (_fs rot)^[j] u := (_mS.mp hm_rem).trans hj_eq.symm
       exact hmj (qB rot u (by omega) (by omega) heq_v)
      have hBne : Bd.Nonempty := by
       by_cases hj7 : 7 <= j
       .
        apply h5_consec_beta ((_fs rot)^[2] u)
        intro k hk
        rw[← Function.iterate_add_apply]
        exact hmemS_of_ne (k + 2) (by omega) (by omega) (by omega)
       .
        apply h5_consec_beta ((_fs rot)^[8] u)
        intro k hk
        rw[← Function.iterate_add_apply]
        exact hmemS_of_ne (k + 8) (by omega) (by omega) (by omega)
      rw[hBd0] at hBne;exact Finset.not_nonempty_empty hBne
     have hcomp_sub_C : q2 rot F \ S ⊆ Cd := by
      intro u hu
      obtain ⟨huF,hunotS⟩ := Finset.mem_sdiff.mp hu
      have hu13 : _fz rot u = 13 := by rw[← qa,(q3 rot F u).mp huF,hF13]
      have hfuS : _fs rot u ∈ S := hno_adj u hu
      have hpuS : (_fs rot).symm u ∈ S := by
       by_contra hnot
       have hpu_mem : (_fs rot).symm u ∈ q2 rot F \ S :=
        Finset.mem_sdiff.mpr ⟨qn rot F huF,hnot⟩
       have := hno_adj _ hpu_mem
       rw[qs] at this;exact hunotS this
      have h3out : _fz rot (rot u) = 3 := by
       have hLfu := (_mF.mp hfuS).2
       have hfu13 : _fz rot (_fs rot u) = 13 := by rw[qo,hu13]
       have hne11 : _fz rot (rot u) ≠ 11 := fun h11 =>
        hunotS (by rw[hS_filt];exact _mF.mpr ⟨huF,Or.inl h11⟩)
       have hrots_ne11 : _fz rot (rot.symm (_fs rot u)) ≠ 11 := by
        rw[q8];exact hne11
       have hr := qe rot q7 q1 hLfu
       have hrots3 : _fz rot (rot.symm (_fs rot u)) = 3 := by
        rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
       rwa[q8] at hrots3
      have h3in : _fz rot (rot.symm u) = 3 := by
       have hLpu := (_mF.mp hpuS).2
       have hpu13 : _fz rot ((_fs rot).symm u) = 13 := by
        rw[← qo,qs];exact hu13
       have hne11 : _fz rot (rot.symm u) ≠ 11 := fun h11 =>
        hunotS (by rw[hS_filt];exact _mF.mpr ⟨huF,Or.inr h11⟩)
       have hrot_ne11 : _fz rot (rot ((_fs rot).symm u)) ≠ 11 := by
        rw[qw];exact hne11
       have hr := qe rot q7 q1 hLpu
       have hrot3 : _fz rot (rot ((_fs rot).symm u)) = 3 := by
        rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
       rwa[qw] at hrot3
      have hcnt3 : 2 <= (q0 rot u.fst).count 3 :=
       qt rot q7 q1 u h3out h3in
      have h13mem : 13 ∈ q0 rot u.fst := (qu rot u.fst 13).mpr ⟨u,rfl,hu13⟩
      have hst := qE wN (qc u.fst)
      simp only[decide_eq_true h13mem,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA] at hst
      have hC := hst.1.2
      simp only[decide_eq_true hcnt3,↓reduceIte] at hC
      exact _mF.mpr ⟨huF,hC⟩
     have hC3 : 3 <= Cd.card := by rw[← hcomp3];exact Finset.card_le_card hcomp_sub_C
     have hC3Q : (3 : ℚ) <= (Cd.card : ℚ) := by exact_mod_cast hC3
     have hAQ : (Ad.card : ℚ) = 10 := by exact_mod_cast (show Ad.card = 10 by omega)
     have hBQ : (Bd.card : ℚ) = 0 := by exact_mod_cast hB0
     linarith
   ·
    have hS_sub : S ⊆ q2 rot F := Finset.filter_subset _ _
    have hcomp1 : (q2 rot F \ S).card = 1 := by
     have := Finset.card_sdiff_add_card_eq_card hS_sub;omega
    obtain ⟨u,hu_uniq⟩ := Finset.card_eq_one.mp hcomp1
    have hu_mem : u ∈ q2 rot F \ S := by rw[hu_uniq];simp
    obtain ⟨huF,hunotS⟩ := Finset.mem_sdiff.mp hu_mem
    have hu13 : _fz rot u = 13 := by rw[← qa,(q3 rot F u).mp huF,hF13]
    have hkS : ∀ k,1 <= k -> k <= 12 -> (_fs rot)^[k] u ∈ S := by
     intro k hk1 hk12
     by_contra hnot
     have hkF : (_fs rot)^[k] u ∈ q2 rot F := by
      rw[q3,zg,(q3 rot F u).mp huF]
     have hmem : (_fs rot)^[k] u ∈ q2 rot F \ S := Finset.mem_sdiff.mpr ⟨hkF,hnot⟩
     rw[hu_uniq] at hmem
     have heq := _mS.mp hmem
     have := qB rot u (i := k) (j := 0) (by omega) (by omega) (by simpa using heq)
     omega
    have hk_size : ∀ k,1 <= k -> k <= 12 -> _fz rot ((_fs rot)^[k] u) = 13 := fun k _ _ => by
     rw[wg,hu13]
    have h1_11 : _fz rot (rot ((_fs rot)^[1] u)) = 11 := by
     have h1S := hkS 1 (by omega) (by omega)
     have h1L := (_mF.mp h1S).2
     have h1_13 := hk_size 1 (by omega) (by omega)
     simp only[Function.iterate_one] at h1L h1_13 ⊢
     have hne11 : _fz rot (rot.symm (_fs rot u)) ≠ 11 := by
      rw[q8];intro h11
      exact hunotS (by rw[hS_filt];exact _mF.mpr ⟨huF,Or.inl h11⟩)
     have hr := qe rot q7 q1 h1L
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
    have h2_3 : _fz rot (rot ((_fs rot)^[2] u)) = 3 :=
     (hS_step _ (hkS 1 (by omega) (by omega))).1 h1_11
    have h3_11 : _fz rot (rot ((_fs rot)^[3] u)) = 11 :=
     (hS_step _ (hkS 2 (by omega) (by omega))).2 h2_3 (hkS 3 (by omega) (by omega))
    have h4_3 : _fz rot (rot ((_fs rot)^[4] u)) = 3 :=
     (hS_step _ (hkS 3 (by omega) (by omega))).1 h3_11
    have h5_11 : _fz rot (rot ((_fs rot)^[5] u)) = 11 :=
     (hS_step _ (hkS 4 (by omega) (by omega))).2 h4_3 (hkS 5 (by omega) (by omega))
    have h6_3 : _fz rot (rot ((_fs rot)^[6] u)) = 3 :=
     (hS_step _ (hkS 5 (by omega) (by omega))).1 h5_11
    have h7_11 : _fz rot (rot ((_fs rot)^[7] u)) = 11 :=
     (hS_step _ (hkS 6 (by omega) (by omega))).2 h6_3 (hkS 7 (by omega) (by omega))
    have h8_3 : _fz rot (rot ((_fs rot)^[8] u)) = 3 :=
     (hS_step _ (hkS 7 (by omega) (by omega))).1 h7_11
    have h9_11 : _fz rot (rot ((_fs rot)^[9] u)) = 11 :=
     (hS_step _ (hkS 8 (by omega) (by omega))).2 h8_3 (hkS 9 (by omega) (by omega))
    have h10_3 : _fz rot (rot ((_fs rot)^[10] u)) = 3 :=
     (hS_step _ (hkS 9 (by omega) (by omega))).1 h9_11
    have h11_11 : _fz rot (rot ((_fs rot)^[11] u)) = 11 :=
     (hS_step _ (hkS 10 (by omega) (by omega))).2 h10_3 (hkS 11 (by omega) (by omega))
    have hb34 := zu rot q7 q1 (d₀ := (_fs rot)^[1] u)
     (hk_size 1 (by omega) (by omega)) h1_11 h2_3 h3_11 h4_3 h5_11
     (_mF.mp (hkS 2 (by omega) (by omega))).2 (_mF.mp (hkS 3 (by omega) (by omega))).2
     (_mF.mp (hkS 4 (by omega) (by omega))).2 (_mF.mp (hkS 5 (by omega) (by omega))).2
    have hb56 := zu rot q7 q1 (d₀ := (_fs rot)^[3] u)
     (hk_size 3 (by omega) (by omega)) h3_11 h4_3 h5_11 h6_3 h7_11
     (_mF.mp (hkS 4 (by omega) (by omega))).2 (_mF.mp (hkS 5 (by omega) (by omega))).2
     (_mF.mp (hkS 6 (by omega) (by omega))).2 (_mF.mp (hkS 7 (by omega) (by omega))).2
    have hb78 := zu rot q7 q1 (d₀ := (_fs rot)^[5] u)
     (hk_size 5 (by omega) (by omega)) h5_11 h6_3 h7_11 h8_3 h9_11
     (_mF.mp (hkS 6 (by omega) (by omega))).2 (_mF.mp (hkS 7 (by omega) (by omega))).2
     (_mF.mp (hkS 8 (by omega) (by omega))).2 (_mF.mp (hkS 9 (by omega) (by omega))).2
    have hb910 := zu rot q7 q1 (d₀ := (_fs rot)^[7] u)
     (hk_size 7 (by omega) (by omega)) h7_11 h8_3 h9_11 h10_3 h11_11
     (_mF.mp (hkS 8 (by omega) (by omega))).2 (_mF.mp (hkS 9 (by omega) (by omega))).2
     (_mF.mp (hkS 10 (by omega) (by omega))).2 (_mF.mp (hkS 11 (by omega) (by omega))).2
    have hsub8 : (Finset.Icc 3 10).image (fun k => (_fs rot)^[k] u) ⊆ Bd := by
     intro x hx
     obtain ⟨k,hk,rfl⟩ := _mI.mp hx
     have hk' := Finset.mem_Icc.mp hk
     have hkS' := hkS k (by omega) (by omega)
     refine _mF.mpr ⟨(_mF.mp hkS').1,(_mF.mp hkS').2,?_⟩
     have hk_cases : k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 := by omega
     rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     . exact hb34.1
     . exact hb34.2
     . exact hb56.1
     . exact hb56.2
     . exact hb78.1
     . exact hb78.2
     . exact hb910.1
     . exact hb910.2
    have hinj : Set.InjOn (fun k => (_fs rot)^[k] u) (Finset.Icc 3 10) := fun i hi j hj hij => by
     have hi' := Finset.mem_Icc.mp hi;have hj' := Finset.mem_Icc.mp hj
     exact qB rot u (by omega) (by omega) hij
    have hB8 : 8 <= Bd.card := by
     have hc := Finset.card_le_card hsub8
     rw[Finset.card_image_of_injOn hinj] at hc
     simpa using hc
    have hBQ : (8 : ℚ) <= (Bd.card : ℚ) := by exact_mod_cast hB8
    have hABQ : (Ad.card : ℚ) + (Bd.card : ℚ) = 12 := by exact_mod_cast (show Ad.card + Bd.card = 12 by omega)
    linarith
 exact ⟨by linarith,fun _ => hge⟩
lemma zU (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  (v : Fin n) {F : qR rot}
  (hF : 14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19) :
  0 <= cv rot v * z9 rot v (.face F) /\
  (F ∈ qj rot v -> (23 : ℚ) / 1000 <= cv rot v * z9 rot v (.face F)) := by
 rw[wm rot q7 q1 qA qv (qc v) F]
 by_cases hmem : F ∈ qj rot v
 .
  rw[if_pos hmem]
  have hge23 : (23 : ℚ) / 1000 <= cv rot v * qW (q0 rot v) (qf rot v) := by
   have hsp_f : q0 rot v ≠ [3,4,4,5] -> qf rot v = false := fun hne => by
    unfold qf;simp [hne]
   have hunit_ge : ∀ (bNum bDen : ℤ),0 < bDen -> (23 : ℚ) / 1000 <= (bNum : ℚ) / (bDen : ℚ) ->
     q0 rot v ≠ [3,4,4,5] ->
     qp (q0 rot v) (qY (q0 rot v) false : ℤ) 84 bNum bDen = true ->
     (23 : ℚ) / 1000 <= cv rot v * qW (q0 rot v) (qf rot v) := by
    intro bNum bDen hb hq hne hcv
    have := ql rot v (qc v) (by omega) hb hcv
    unfold qW;rw[hsp_f hne]
    have hcomm : ((qY (q0 rot v) false : ℚ) / 84) * cv rot v =
      cv rot v * ((qY (q0 rot v) false : ℚ) / 84) := mul_comm _ _
    rw[← hcomm];norm_num at this ⊢;linarith
   have hs4041 := qE wR (qc v)
   simp only[_bA] at hs4041
   have hsN := qE jZ (qc v)
   unfold qj at hmem;dsimp only at hmem
   split_ifs at hmem with hTS
   .
    have hne : q0 rot v ≠ [3,4,4,5] := fun h => by rw[h] at hTS;simp [qL] at hTS
    have hc := hs4041.1;simp only[hTS,Bool.true_or,↓reduceIte] at hc
    exact hunit_ge 23 1000 (by omega) (by norm_num) hne hc
   .
    cases hL : q0 rot v with
    | nil => simp [hL] at hmem
    | cons a L1 =>
     cases L1 with
     | nil => simp [hL] at hmem
     | cons b L2 =>
      cases L2 with
      | nil => simp [hL] at hmem
      | cons c L3 =>
       cases L3 with
       | nil =>
        rw[hL] at hmem;dsimp only at hmem;unfold zo at hmem
        split_ifs at hmem with h1 h2 h3 h4 h5 h6
        . have := (_mF.mp hmem).2;omega
        . have := (_mF.mp hmem).2;omega
        . have := (_mF.mp hmem).2;omega
        .
         obtain ⟨rfl,rfl,rfl⟩ := h4
         have hne : q0 rot v ≠ [3,4,4,5] := by rw[hL];decide
         have hc := hs4041.2
         have hbeq : (q0 rot v == [3,6,7]) = true := _bE.mpr hL
         simp only[hbeq,Bool.true_or,↓reduceIte] at hc
         rw[← hL];exact hunit_ge 109 1000 (by omega) (by norm_num) hne hc
        .
         obtain ⟨rfl,hb7,hbc,hc10⟩ := h5
         have hne : q0 rot v ≠ [3,4,4,5] := by rw[hL];simp
         have hcv : qp (q0 rot v) (qY (q0 rot v) false : ℤ) 84 23 1000 = true := by
          have h1' : qp [3,b,c] (qY [3,b,c] false : ℤ) 84 23 1000 = true := by
           rw[hL] at hsN
           change (if 7 <= b /\ b <= c /\ c <= 10 then _ else _) = true at hsN
           rw[if_pos ⟨hb7,hbc,hc10⟩] at hsN;exact hsN
          rwa[hL]
         rw[← hL];exact hunit_ge 23 1000 (by omega) (by norm_num) hne hcv
        . have := (_mF.mp hmem).2;omega
        . simp at hmem
       | cons d L4 =>
        cases L4 with
        | nil =>
         rw[hL] at hmem;dsimp only at hmem;unfold zl at hmem
         split_ifs at hmem with h1 h2 h3 h4 h5 h6 h7
         .
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h1
          have hne : q0 rot v ≠ [3,4,4,5] := by rw[hL];decide
          have hcv : qp (q0 rot v) (qY (q0 rot v) false : ℤ) 84 23 1000 = true := by
           have hc := hs4041.1
           have hm : (match q0 rot v with | [3,3,3,d] => decide (5 <= d /\ d <= 10) | _ => false) = true := by
            rw[hL];decide
           simp only[hm,Bool.or_true,Bool.true_or,↓reduceIte] at hc;exact hc
          rw[← hL];exact hunit_ge 23 1000 (by omega) (by norm_num) hne hcv
         . have := (_mF.mp hmem).2;omega
         .
          obtain ⟨rfl,rfl,rfl,hd6,hd10⟩ := h3
          have hne : q0 rot v ≠ [3,4,4,5] := by rw[hL];simp
          have hcv : qp (q0 rot v) (qY (q0 rot v) false : ℤ) 84 23 1000 = true := by
           have hc := hs4041.1
           have hm : (match q0 rot v with | [3,3,3,d] => decide (5 <= d /\ d <= 10) | _ => false) = true := by
            rw[hL];exact decide_eq_true ⟨by omega,hd10⟩
           simp only[hm,Bool.or_true,Bool.true_or,↓reduceIte] at hc;exact hc
          rw[← hL];exact hunit_ge 23 1000 (by omega) (by norm_num) hne hcv
         . have := (_mF.mp hmem).2;omega
         . have := (_mF.mp hmem).2;omega
         .
          exfalso
          have hsp := of_decide_eq_true h7
          obtain ⟨hL',t₀,_,ht0m,_,ht03,_,_,ht011,_,_⟩ := hsp
          obtain ⟨t,htF,rfl⟩ := _mI.mp hmem
          have ht_eq := qF rot (by rw[hL'];decide)
           ((q6 v t).mp (_mF.mp htF).1)
           ((q6 v t₀).mp ht0m) (_mF.mp htF).2 ht03
          rw[ht_eq,ht011] at hF;omega
         . simp at hmem
         . simp at hmem
        | cons e L5 =>
         cases L5 with
         | nil =>
          rw[hL] at hmem;dsimp only at hmem;unfold w0 at hmem
          split_ifs at hmem with h1
          .
           obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h1
           have hne : q0 rot v ≠ [3,4,4,5] := by rw[hL];decide
           have hc := hs4041.1
           have hbeq : (q0 rot v == [3,3,3,3,5]) = true := _bE.mpr hL
           simp only[hbeq,Bool.or_true,↓reduceIte] at hc
           rw[← hL];exact hunit_ge 23 1000 (by omega) (by norm_num) hne hc
          . simp at hmem
         | cons _ _ => rw[hL] at hmem;simp at hmem
  exact ⟨by linarith,fun _ => hge23⟩
 . rw[if_neg hmem,mul_zero];exact ⟨le_rfl,fun h => absurd h hmem⟩
noncomputable def qQ (rot : _P G) (e : G.Dart) : G.Dart :=
 _fs rot (rot e)
lemma zF (rot : _P G)
  (q1 : _HR rot)
  {e : G.Dart} (h3 : _fz rot (rot e) = 3) :
  (qQ rot e).fst = (rot e).snd /\
  _fz rot (qQ rot e) = 3 /\
  _fs rot (qQ rot e) = e.symm /\
  qM rot (qQ rot e) = qy rot e /\
  rot.symm (qQ rot e) = (rot e).symm /\
  _fz rot (rot (qQ rot e)) = _fz rot (rot.symm e.symm) := by
 have hfst : (qQ rot e).fst = (rot e).snd := qS rot q1 (rot e)
 have hsz : _fz rot (qQ rot e) = 3 := by unfold qQ;rw[qo,h3]
 have hfs : _fs rot (qQ rot e) = e.symm := by
  have hse : _fz rot e.symm = 3 := by rw[← qh];exact h3
  have hcyc := qq rot e.symm
  rw[hse] at hcyc
  have h1 : _fs rot e.symm = rot e := by
   change rot e.symm.symm = rot e;rw[SimpleGraph.Dart.symm_symm]
  simpa[qQ,Function.iterate_succ_apply,h1] using hcyc
 have hopp : qM rot (qQ rot e) = qy rot e := by
  unfold qM;rw[hfs,SimpleGraph.Dart.symm_symm]
 have hrots : rot.symm (qQ rot e) = (rot e).symm := qz rot (rot e)
 have hrot_sz : _fz rot (rot (qQ rot e)) = _fz rot (rot.symm e.symm) := by
  rw[qh,← qz rot (qQ rot e),hfs]
 exact ⟨hfst,hsz,hfs,hopp,hrots,hrot_sz⟩
lemma wJ (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  {e : G.Dart} {N a b : ℕ} (hN : 14 <= N)
  (heN : _fz rot e = N) (he3 : _fz rot (rot e) = 3)
  (ha6 : 6 <= a) (hb6 : 6 <= b) (hab7 : 7 <= a \/ 7 <= b) (ha10 : a <= 10) (hb10 : b <= 10)
  (hL1 : q0 rot e.fst = [3,a,N])
  (hL2 : q0 rot (_fs rot e).fst = [3,b,N]) :
  q0 rot (qQ rot e).fst = [3,min a b,max a b] := by
 set t := qQ rot e
 set w := t.fst
 obtain ⟨_,ht3,_,_,hrots,hrot_sz⟩ := zF rot q1 he3
 have ha_sz : _fz rot (rot.symm t) = a := by
  rw[hrots,← qh,qH rot q1 (by rw[hL1];rfl)]
  have hr := qe rot q7 q1 hL1
  rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
 have hb_sz : _fz rot (rot t) = b := by
  rw[hrot_sz,← qz rot e,
   qG rot q1 (by rw[hL2];rfl)]
  have hfeN : _fz rot (_fs rot e) = N := by rw[qo,heN]
  have hrots_fe : _fz rot (rot.symm (_fs rot e)) = 3 := by
   rw[q8,he3]
  have hr := qe rot q7 q1 hL2
  rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
 have hne1 : t ≠ rot t := (zj rot q7 q1 t).symm
 have hne2 : t ≠ rot.symm t := (z2 rot q7 q1 t).symm
 have hne3 : rot t ≠ rot.symm t := zy rot q7 q1 t
 have hsub3 : ({t,rot t,rot.symm t} : Finset G.Dart) ⊆ qd G w := by
  intro x hx;simp only[_mN,_mS] at hx
  rcases hx with rfl | rfl | rfl
  . exact (q6 _ _).mpr rfl
  . exact (q6 _ _).mpr (qx rot q1 t)
  . exact (q6 _ _).mpr (qg rot q1 t)
 have hdeg_eq3 : qd G w = {t,rot t,rot.symm t} := by
  by_contra hne_set
  have hss : ({t,rot t,rot.symm t} : Finset G.Dart) ⊂ qd G w :=
   lt_of_le_of_ne hsub3 (Ne.symm hne_set)
  obtain ⟨d₄,hd4_mem,hd4_not⟩ := Finset.exists_of_ssubset hss
  simp only[_mN,_mS,not_or] at hd4_not
  have hsub4 : ({d₄,t,rot t,rot.symm t} : Finset G.Dart) ⊆ qd G w :=
   Finset.insert_subset hd4_mem hsub3
  have hle := wt rot qA w hsub4
  rw[Finset.sum_insert (by simp [hd4_not.1,hd4_not.2.1,hd4_not.2.2]),
   Finset.sum_insert (by simp [hne1,hne2]),Finset.sum_insert (by simp [hne3]),
   Finset.sum_singleton,ht3,hb_sz,ha_sz] at hle
  have hi4 := qK (by omega : 0 < 3) (qA d₄)
  have hia : (a : ℚ)⁻¹ <= (6 : ℚ)⁻¹ := qK (by omega : 0 < 6) ha6
  have hib : (b : ℚ)⁻¹ <= (6 : ℚ)⁻¹ := qK (by omega : 0 < 6) hb6
  have hp := qv w
  rcases hab7 with ha7 | hb7
  .
   have hia7 : (a : ℚ)⁻¹ <= (7 : ℚ)⁻¹ := qK (by omega : 0 < 7) ha7
   linarith
  .
   have hib7 : (b : ℚ)⁻¹ <= (7 : ℚ)⁻¹ := qK (by omega : 0 < 7) hb7
   linarith
 have hms : (qd G w).val.map (_fz rot) = ({3,b,a} : Multiset ℕ) := by
  rw[hdeg_eq3,Finset.insert_val_of_notMem (by simp [hne1,hne2]),
   Finset.insert_val_of_notMem (by simp [hne3]),Finset.singleton_val,
   Multiset.map_cons,Multiset.map_cons,Multiset.map_singleton,ht3,hb_sz,ha_sz]
  rfl
 have hms_eq : (qd G w).val.map (_fz rot) = ([3,min a b,max a b] : Multiset ℕ) := by
  rw[hms]
  rcases le_total a b with hab | hba
  .
   rw[min_eq_left hab,max_eq_right hab]
   change (([3,b,a] : List ℕ) : Multiset ℕ) = ([3,a,b] : Multiset ℕ)
   rw[Multiset.coe_eq_coe];exact List.Perm.cons 3 (List.Perm.swap a b [])
  . rw[min_eq_right hba,max_eq_left hba];rfl
 unfold q0;rw[hms_eq]
 have hsort : ([3,min a b,max a b] : List ℕ).Pairwise (· <= ·) := by
  simp only[List.pairwise_cons,List.Pairwise.nil,_lC,_lN,or_false,
   forall_eq_or_imp,forall_eq,and_true]
  exact ⟨⟨le_min (by omega) (by omega),le_max_of_le_left (by omega)⟩,⟨min_le_max,fun _ h => h.elim⟩⟩
 have hperm : (([3,min a b,max a b] : Multiset ℕ).sort (· <= ·)).Perm [3,min a b,max a b] := by
  rw[← Multiset.coe_eq_coe];exact Multiset.sort_eq _ _
 exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Multiset.pairwise_sort _ _) hsort
noncomputable def zc (rot : _P G) (d : G.Dart) : ℚ :=
 if _fz rot (rot d) = 3 then
  if _fz rot (rot.symm d) = 3 then (cv rot d.fst * q5 rot d) / 2
  else cv rot d.fst * q5 rot d
 else 0
noncomputable def zm (rot : _P G) (d : G.Dart) : ℚ :=
 if _fz rot (rot.symm d) = 3 then
  if _fz rot (rot d) = 3 then (cv rot d.fst * q5 rot d) / 2
  else cv rot d.fst * q5 rot d
 else 0
lemma wU (rot : _P G) (F : qR rot)
  (h0 : ∀ d ∈ q2 rot F,_fz rot (rot d) ≠ 3 -> _fz rot (rot.symm d) ≠ 3 ->
   q5 rot d = 0) :
  ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d =
   ∑ e ∈ (q2 rot F).filter (fun e => _fz rot (rot e) = 3),
    (zc rot e + zm rot (_fs rot e)) := by
 set E3 := (q2 rot F).filter (fun e => _fz rot (rot e) = 3)
 have hpt : ∀ d ∈ q2 rot F,
   cv rot d.fst * q5 rot d = zc rot d + zm rot d := by
  intro d hd
  unfold zc zm
  split_ifs with h1 h2 h2'
  . ring
  . ring
  . ring
  . rw[h0 d hd h1 h2',mul_zero];ring
 rw[Finset.sum_congr rfl hpt,Finset.sum_add_distrib]
 have hs1 : ∑ d ∈ q2 rot F,zc rot d = ∑ e ∈ E3,zc rot e := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
  have hne : _fz rot (rot d) ≠ 3 := fun h => hnot (_mF.mpr ⟨hd,h⟩)
  unfold zc;rw[if_neg hne]
 have hs2 : ∑ d ∈ q2 rot F,zm rot d = ∑ e ∈ E3,zm rot (_fs rot e) := by
  have hbij : ∑ d ∈ q2 rot F,zm rot d =
    ∑ e ∈ q2 rot F,zm rot (_fs rot e) := by
   symm
   refine Finset.sum_bij (fun e _ => _fs rot e)
    (fun e he => q9 rot F he)
    (fun _ _ _ _ h => (_fs rot).injective h)
    (fun d hd => ⟨(_fs rot).symm d,qn rot F hd,
     qs (_fs rot) d⟩)
    (fun _ _ => rfl)
  rw[hbij]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
  have hne : _fz rot (rot e) ≠ 3 := fun h => hnot (_mF.mpr ⟨he,h⟩)
  unfold zm
  rw[q8,if_neg hne]
 rw[hs1,hs2,Finset.sum_add_distrib]
lemma wz (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {d : G.Dart} {N : ℕ} (hN : 14 <= N /\ N <= 41 /\ N ≠ 19)
  (hdN : _fz rot d = N) (h3 : 3 ∈ q0 rot d.fst) :
  _fz rot (rot d) = 3 \/ _fz rot (rot.symm d) = 3 := by
 have hNmem : N ∈ q0 rot d.fst := (qu rot d.fst N).mpr ⟨d,rfl,hdN⟩
 have hst := qE jV (qc d.fst)
 have hstN := (List.all_eq_true.mp hst) N hNmem
 have hNbool : (jf N || N == 40 || N == 41) = true := by
  unfold jf;simp only[_bO,decide_eq_true_eq,_bE];omega
 simp only[hNbool,Bool.not_true,Bool.false_eq_true,↓reduceIte,decide_eq_true h3,
  _bA,_bO,_bE] at hstN
 rcases hstN.1 with hlen3 | h333N
 .
  cases hL : q0 rot d.fst with
  | nil => simp [hL] at hlen3
  | cons a L1 =>
   cases L1 with
   | nil => simp [hL] at hlen3
   | cons b L2 =>
    cases L2 with
    | nil => simp [hL] at hlen3
    | cons c L3 =>
     cases L3 with
     | nil =>
      rw[hL] at h3
      have hr := qe rot q7 q1 hL
      simp only[_lC,_lN,or_false] at h3
      rcases hr with ⟨h0,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h0,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h0,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;>
       rcases h3 with rfl | rfl | rfl <;> omega
     | cons _ _ => simp [hL] at hlen3
 .
  left
  have hmem : _fz rot (rot d) ∈ q0 rot d.fst := zz rot q1 d
  rw[h333N] at hmem;simp only[_lC,_lN,or_false] at hmem
  rcases hmem with h | h | h | h
  . exact h
  . exact h
  . exact h
  .
   exfalso
   have hcntN : (q0 rot d.fst).count N = 1 := by
    rw[h333N];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
   exact zj rot q7 q1 d
    (qF rot hcntN (qx rot q1 d) rfl h hdN)
lemma ze (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (d : G.Dart) (hcnt : (q0 rot d.fst).count 3 = 1) :
  ¬(_fz rot (rot d) = 3 /\ _fz rot (rot.symm d) = 3) := fun ⟨h1,h2⟩ => by
 have := qt rot q7 q1 d h1 h2;omega
lemma yG (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  {F : qR rot} (hN : 14 <= q4 rot F /\ q4 rot F <= 39 /\ q4 rot F ≠ 19) :
  0 <= qO rot (.face F) /\
  ((∃ v : Fin n,z5 rot v (.face F) ≠ 0) -> (2 : ℚ) / 10000 <= qO rot (.face F)) := by
 set N := q4 rot F
 have hF14 : 14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19 := ⟨hN.1,by omega,hN.2.2⟩
 have hp2_nn : ∀ v : Fin n,0 <= cv rot v * z9 rot v (.face F) := fun v =>
  (zU rot q7 q1 qA qv qc v hF14).1
 have hdart_tab : ∀ d ∈ q2 rot F,
   let L := q0 rot d.fst
   let w := cv rot d.fst * q5 rot d
   (3 ∉ L -> q5 rot d = 0) /\
   (3 ∈ L -> wb N L = true -> -(78 : ℚ) / 10000 <= w) /\
   (3 ∈ L -> wb N L = false -> (16 : ℚ) / 1000 <= w) := by
  intro d hd
  have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hd]
  have hNmem : N ∈ q0 rot d.fst := (qu rot d.fst N).mpr ⟨d,rfl,hdN⟩
  have ht := qE yM (qc d.fst)
  simp only[List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) N
    if !(3 ∈ q0 rot d.fst) then w == 0
    else if wb N (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-78) 10000
    else qp (q0 rot d.fst) w 84 16 1000) = true := by
   have h1 : (q0 rot d.fst).all (fun k =>
     if !jf k then true
     else
      let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) k
      if !(3 ∈ q0 rot d.fst) then w == 0
      else if wb k (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-78) 10000
      else qp (q0 rot d.fst) w 84 16 1000) = true := by
    cases qk rot d.fst <;> cases qf rot d.fst
    . exact ht.1.1
    . exact ht.1.2
    . exact ht.2.1
    . exact ht.2.2
   have h2 := (List.all_eq_true.mp h1) N hNmem
   have hNb : jf N = true := by unfold jf;exact decide_eq_true hN
   simp only[hNb,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h2;exact h2
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) N : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hdN];push_cast;ring
  refine ⟨?_,?_,?_⟩
  .
   intro h3n
   simp only[decide_eq_false h3n,Bool.not_false,↓reduceIte,_bE] at hts
   have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) N = 0 := by
    exact_mod_cast hts
   unfold q5 zk;rw[hdN,h0];simp
  .
   intro h3 hA
   simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hA,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro h3 hAf
   simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hAf,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
 set E3 := (q2 rot F).filter (fun e => _fz rot (rot e) = 3)
 have hsum_p1 : ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d =
   ∑ e ∈ E3,(zc rot e + zm rot (_fs rot e)) := by
  apply wU
  intro d hd h1 h2
  apply (hdart_tab d hd).1
  intro h3
  have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hd]
  rcases wz rot q7 q1 qc hF14 hdN h3 with h | h
  . exact h1 h
  . exact h2 h
 by_cases hE3 : E3.Nonempty
 ·
  set E3_AA := E3.filter (fun e => wb N (q0 rot e.fst) = true /\
   wb N (q0 rot (_fs rot e).fst) = true)
  have hAN_decomp : ∀ {L : List ℕ},wb N L = true -> ∃ a,7 <= a /\ a <= 10 /\ L = [3,a,N] := by
   intro L hA;unfold wb at hA;simp only[_bO,_bE] at hA
   rcases hA with ((rfl | rfl) | rfl) | rfl
   . exact ⟨7,by omega,by omega,rfl⟩
   . exact ⟨8,by omega,by omega,rfl⟩
   . exact ⟨9,by omega,by omega,rfl⟩
   . exact ⟨10,by omega,by omega,rfl⟩
  have hapex_info : ∀ e ∈ E3_AA,
    (∃ a b,7 <= a /\ a <= b /\ b <= 10 /\ q0 rot (qQ rot e).fst = [3,a,b]) /\
    (23 : ℚ) / 1000 <= cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) := by
   intro e he
   obtain ⟨heE3,hA1,hA2⟩ := _mF.mp he
   obtain ⟨heF,he3⟩ := _mF.mp heE3
   have heN : _fz rot e = N := by rw[← qa,(q3 rot F e).mp heF]
   obtain ⟨a,ha7,ha10,hL1⟩ := hAN_decomp hA1
   obtain ⟨b,hb7,hb10,hL2⟩ := hAN_decomp hA2
   have hwL := wJ rot q7 q1 qA qv hF14.1 heN he3
    (by omega) (by omega) (Or.inl ha7) ha10 hb10 hL1 hL2
   refine ⟨⟨min a b,max a b,by omega,by omega,by omega,hwL⟩,?_⟩
   apply (zU rot q7 q1 qA qv qc _ hF14).2
   unfold qj;dsimp only
   have hTSf : qL (q0 rot (qQ rot e).fst) = false := by
    rw[hwL];unfold qL;simp;omega
   rw[if_neg (by simp [hTSf]),hwL];dsimp only
   unfold zo
   rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos ⟨rfl,by omega,by omega,by omega⟩]
   refine _mF.mpr ⟨_mI.mpr ⟨qQ rot e,?_,?_⟩,hF14⟩
   . exact _mF.mpr ⟨(q6 _ _).mpr rfl,(zF rot q1 he3).2.1⟩
   . rw[(zF rot q1 he3).2.2.2.1];exact (q3 rot F e).mp heF
  have hapex_inj : Set.InjOn (fun e => (qQ rot e).fst) (E3_AA : Set G.Dart) := by
   intro e₁ he₁ e₂ he₂ heq
   obtain ⟨⟨a,b,ha7,hab,hb10,hL1⟩,_⟩ := hapex_info e₁ he₁
   have he1_3 : _fz rot (rot e₁) = 3 := (_mF.mp (_mF.mp he₁).1).2
   have he2_3 : _fz rot (rot e₂) = 3 := (_mF.mp (_mF.mp he₂).1).2
   have hcnt3 : (q0 rot (qQ rot e₁).fst).count 3 = 1 := by
    rw[hL1];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
   have ht_eq : qQ rot e₁ = qQ rot e₂ :=
    qF rot hcnt3 rfl heq.symm
     (zF rot q1 he1_3).2.1 (zF rot q1 he2_3).2.1
   exact rot.injective ((_fs rot).injective ht_eq)
  have hp2_ge : ∑ e ∈ E3_AA,cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) <=
    ∑ v : Fin n,cv rot v * z9 rot v (.face F) := by
   rw[← Finset.sum_image (f := fun v => cv rot v * z9 rot v (.face F)) (fun x hx y hy h => hapex_inj hx hy h)]
   exact Finset.sum_le_univ_sum_of_nonneg hp2_nn
  have hE3_AA_sub : E3_AA ⊆ E3 := Finset.filter_subset _ _
  have hcf_ge : ∑ e ∈ E3,(zc rot e + zm rot (_fs rot e) +
    if e ∈ E3_AA then cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) else 0) <=
    qO rot (.face F) := by
   rw[zv,hsum_p1,Finset.sum_add_distrib,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hE3_AA_sub]
   linarith
  have hterm_ge : ∀ e ∈ E3,(2 : ℚ) / 10000 <= zc rot e + zm rot (_fs rot e) +
    if e ∈ E3_AA then cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) else 0 := by
   intro e heE3
   obtain ⟨heF,he3⟩ := _mF.mp heE3
   set w := _fs rot e
   have hwF : w ∈ q2 rot F := q9 rot F heF
   have hw3 : _fz rot (rot.symm w) = 3 := by rw[q8,he3]
   have he3mem : 3 ∈ q0 rot e.fst := by rw[← he3];exact zz rot q1 e
   have hw3mem : 3 ∈ q0 rot w.fst := by rw[← hw3];exact z3 rot q1 w
   have hstart_A : wb N (q0 rot e.fst) = true -> -(78 : ℚ) / 10000 <= zc rot e := fun hA => by
    obtain ⟨a,ha7,ha10,hL⟩ := hAN_decomp hA
    have hcnt : (q0 rot e.fst).count 3 = 1 := by
     rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
    have hnot := ze rot q7 q1 e hcnt
    unfold zc;rw[if_pos he3,if_neg (fun h => hnot ⟨he3,h⟩)]
    exact (hdart_tab e heF).2.1 he3mem hA
   have hstart_nonA : wb N (q0 rot e.fst) = false -> (8 : ℚ) / 1000 <= zc rot e := fun hAf => by
    have h16 := (hdart_tab e heF).2.2 he3mem hAf
    unfold zc;rw[if_pos he3];split_ifs <;> linarith
   have hend_A : wb N (q0 rot w.fst) = true -> -(78 : ℚ) / 10000 <= zm rot w := fun hA => by
    obtain ⟨b,hb7,hb10,hL⟩ := hAN_decomp hA
    have hcnt : (q0 rot w.fst).count 3 = 1 := by
     rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
    have hnot := ze rot q7 q1 w hcnt
    unfold zm;rw[if_pos hw3,if_neg (fun h => hnot ⟨h,hw3⟩)]
    exact (hdart_tab w hwF).2.1 hw3mem hA
   have hend_nonA : wb N (q0 rot w.fst) = false -> (8 : ℚ) / 1000 <= zm rot w := fun hAf => by
    have h16 := (hdart_tab w hwF).2.2 hw3mem hAf
    unfold zm;rw[if_pos hw3];split_ifs <;> linarith
   cases hA1 : wb N (q0 rot e.fst) <;> cases hA2 : wb N (q0 rot w.fst)
   .
    have hnot : e ∉ E3_AA := fun h => by have := (_mF.mp h).2.1;rw[hA1] at this;simp at this
    rw[if_neg hnot];linarith [hstart_nonA hA1,hend_nonA hA2]
   .
    have hnot : e ∉ E3_AA := fun h => by have := (_mF.mp h).2.1;rw[hA1] at this;simp at this
    rw[if_neg hnot];linarith [hstart_nonA hA1,hend_A hA2]
   .
    have hnot : e ∉ E3_AA := fun h => by have := (_mF.mp h).2.2;rw[hA2] at this;simp at this
    rw[if_neg hnot];linarith [hstart_A hA1,hend_nonA hA2]
   .
    have hmem : e ∈ E3_AA := _mF.mpr ⟨heE3,hA1,hA2⟩
    rw[if_pos hmem]
    linarith [hstart_A hA1,hend_A hA2,(hapex_info e hmem).2]
  have hE3_pos : (1 : ℚ) <= (E3.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hE3
  have hsum_ge : (2 : ℚ) / 10000 <= qO rot (.face F) := by
   calc
    (2 : ℚ) / 10000 <= (2 : ℚ) / 10000 * (E3.card : ℚ) := by linarith
    _ = ∑ _e ∈ E3,((2 : ℚ) / 10000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
    _ <= ∑ e ∈ E3,(zc rot e + zm rot (_fs rot e) +
      if e ∈ E3_AA then cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) else 0) :=
      Finset.sum_le_sum hterm_ge
    _ <= qO rot (.face F) := hcf_ge
  exact ⟨by linarith,fun _ => hsum_ge⟩
 ·
  have hE3_empty : E3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE3
  have hcf_p2 : qO rot (.face F) = ∑ v : Fin n,cv rot v * z9 rot v (.face F) := by
   rw[zv,hsum_p1,hE3_empty,Finset.sum_empty,zero_add]
  have hnn : 0 <= qO rot (.face F) := by rw[hcf_p2];exact Finset.sum_nonneg (fun v _ => hp2_nn v)
  refine ⟨hnn,fun ⟨v,hv⟩ => ?_⟩
  have hp1_0 : zQ rot v (.face F) = 0 := by
   unfold zQ
   refine Finset.sum_eq_zero fun d hd => ?_
   have hdF : d ∈ q2 rot F := (q3 rot F d).mpr (_mF.mp hd).2
   apply (hdart_tab d hdF).1;intro h3
   have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hdF]
   rcases wz rot q7 q1 qc hF14 hdN h3 with h1 | h2
   . have : d ∈ E3 := _mF.mpr ⟨hdF,h1⟩;rw[hE3_empty] at this;simp at this
   .
    have : (_fs rot).symm d ∈ E3 := _mF.mpr
     ⟨qn rot F hdF,by rw[qw,h2]⟩
    rw[hE3_empty] at this;simp at this
  have hp2_ne : z9 rot v (.face F) ≠ 0 := by intro h;apply hv;unfold z5;rw[hp1_0,h,add_zero]
  have hmem_sp : F ∈ qj rot v := by
   rw[wm rot q7 q1 qA qv (qc v) F] at hp2_ne
   by_contra hnot;rw[if_neg hnot] at hp2_ne;exact hp2_ne rfl
  have hge23 := (zU rot q7 q1 qA qv qc v hF14).2 hmem_sp
  have hle := Finset.single_le_sum (fun w _ => hp2_nn w) (_mU v)
  rw[← hcf_p2] at hle;linarith
lemma jn (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  {F : qR rot} (hN4041 : q4 rot F = 40 \/ q4 rot F = 41)
  {e₀ : G.Dart} (he0F : e₀ ∈ q2 rot F)
  (he0_7 : _fz rot (rot e₀) = 7)
  (he1_3 : _fz rot (rot (_fs rot e₀)) = 3)
  (he2_3 : _fz rot (rot (_fs rot (_fs rot e₀))) = 3)
  (hLe1 : q0 rot (_fs rot e₀).fst = [3,7,q4 rot F])
  (hLe2 : q0 rot (_fs rot (_fs rot e₀)).fst = [3,3,3,q4 rot F])
  (hLe3 : q0 rot (_fs rot (_fs rot (_fs rot e₀))).fst = [3,3,3,q4 rot F]) :
  ∃ w₂ : Fin n,F ∈ qj rot w₂ := by
 set N := q4 rot F
 set f := _fs rot
 set e₁ := f e₀;set e₂ := f e₁;set e₃ := f e₂
 have he1F : e₁ ∈ q2 rot F := q9 rot F he0F
 have he2F : e₂ ∈ q2 rot F := q9 rot F he1F
 have he3F : e₃ ∈ q2 rot F := q9 rot F he2F
 set t₃ := qQ rot e₂
 set w₂ := t₃.fst
 obtain ⟨_,ht3_3,_,ht3_opp,ht3_rots,ht3_rot_sz⟩ := zF rot q1 he2_3
 have he2N : _fz rot e₂ = N := by rw[← qa,(q3 rot F e₂).mp he2F]
 have he3N : _fz rot e₃ = N := by rw[← qa,(q3 rot F e₃).mp he3F]
 have hdeg_e2 : Nat.card (G.neighborSet e₂.fst) = 4 := by rw[← zq,hLe2];rfl
 have hdeg_e3 : Nat.card (G.neighborSet e₃.fst) = 4 := by rw[← zq,hLe3];rfl
 have hrots_t3_3 : _fz rot (rot.symm t₃) = 3 := by
  rw[ht3_rots,← qh]
  have hmem : _fz rot (rot (rot e₂)) ∈ q0 rot e₂.fst :=
   (qu rot e₂.fst _).mpr ⟨rot (rot e₂),by rw[qx rot q1,qx rot q1],rfl⟩
  rw[hLe2] at hmem;simp only[_lC,_lN,or_false] at hmem
  rcases hmem with h | h | h | h
  . exact h
  . exact h
  . exact h
  .
   exfalso
   have hcntN : (q0 rot e₂.fst).count N = 1 := by
    rw[hLe2];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
   have heq := qF rot hcntN (by rw[qx rot q1,qx rot q1]) rfl h he2N
   exact zL rot q7 q1 e₂ heq
 have hrot_t3_3 : _fz rot (rot t₃) = 3 := by
  rw[ht3_rot_sz,← qz rot e₂]
  have hmem : _fz rot (rot.symm (rot.symm e₃)) ∈ q0 rot e₃.fst :=
   (qu rot e₃.fst _).mpr ⟨rot.symm (rot.symm e₃),by rw[qg rot q1,qg rot q1],rfl⟩
  rw[hLe3] at hmem;simp only[_lC,_lN,or_false] at hmem
  rcases hmem with h | h | h | h
  . exact h
  . exact h
  . exact h
  .
   exfalso
   have hcntN : (q0 rot e₃.fst).count N = 1 := by
    rw[hLe3];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
   have heq := qF rot hcntN (by rw[qg rot q1,qg rot q1]) rfl h he3N
   have heq' : rot (rot e₃) = e₃ := by
    calc
     rot (rot e₃) = rot (rot (rot.symm (rot.symm e₃))) := by rw[heq]
     _ = e₃ := by rw[qs,qs]
   exact zL rot q7 q1 e₃ heq'
 have hw2_cnt3 : 3 <= (q0 rot w₂).count 3 := by
  rw[ws]
  have hsub : ({t₃,rot t₃,rot.symm t₃} : Finset G.Dart) ⊆ (qd G w₂).filter (fun d => _fz rot d = 3) := by
   intro x hx;simp only[_mN,_mS] at hx
   rcases hx with rfl | rfl | rfl
   . exact _mF.mpr ⟨(q6 _ _).mpr rfl,ht3_3⟩
   . exact _mF.mpr ⟨(q6 _ _).mpr (qx rot q1 t₃),hrot_t3_3⟩
   . exact _mF.mpr ⟨(q6 _ _).mpr (qg rot q1 t₃),hrots_t3_3⟩
  have hcard : ({t₃,rot t₃,rot.symm t₃} : Finset G.Dart).card = 3 := by
   rw[Finset.card_insert_of_notMem (by simp [(zj rot q7 q1 t₃).symm,
    (z2 rot q7 q1 t₃).symm]),Finset.card_pair (zy rot q7 q1 t₃)]
  linarith [Finset.card_le_card hsub]
 have hw2_not_big : ∀ d ≥ 11,q0 rot w₂ ≠ [3,3,3,d] := by
  intro d hd11 hLw2
  have hdeg_w2 : Nat.card (G.neighborSet w₂) = 4 := by rw[← zq,hLw2];rfl
  have hd_t3 : _fz rot (rot.symm (rot.symm t₃)) = d := by
   have hcntd : (q0 rot w₂).count d = 1 := by
    rw[hLw2];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
   obtain ⟨p,hp_mem,hp_sz,_⟩ := qm rot w₂ d hcntd
   have hsub4 : ({t₃,rot t₃,rot.symm t₃,rot.symm (rot.symm t₃)} : Finset G.Dart) ⊆ qd G w₂ := by
    intro x hx;simp only[_mN,_mS] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact (q6 _ _).mpr rfl
    . exact (q6 _ _).mpr (qx rot q1 t₃)
    . exact (q6 _ _).mpr (qg rot q1 t₃)
    . exact (q6 _ _).mpr (by rw[qg rot q1,qg rot q1])
   have hne_rr : rot.symm (rot.symm t₃) ≠ t₃ := fun h =>
    zL rot q7 q1 t₃ (by calc rot (rot t₃) = rot (rot (rot.symm (rot.symm t₃))) := by rw[h]
     _ = t₃ := by rw[qs,qs])
   have hne_rr1 : rot.symm (rot.symm t₃) ≠ rot t₃ := fun h => by
    have h3 : rot^[3] (rot.symm (rot.symm t₃)) = rot.symm (rot.symm t₃) := by
     change rot (rot (rot (rot.symm (rot.symm t₃)))) = _;rw[qs,qs,← h]
    have hfst' : (rot.symm (rot.symm t₃)).fst = w₂ := by rw[qg rot q1,qg rot q1]
    have := zI rot q1 (rot.symm (rot.symm t₃)) (i := 3) (j := 0)
     (by rw[hfst',hdeg_w2];omega) (by rw[hfst',hdeg_w2];omega) (by simpa using h3)
    omega
   have hne_rr2 : rot.symm (rot.symm t₃) ≠ rot.symm t₃ := fun h =>
    z2 rot q7 q1 (rot.symm t₃) h
   have hcard4 : ({t₃,rot t₃,rot.symm t₃,rot.symm (rot.symm t₃)} : Finset G.Dart).card = 4 := by
    rw[Finset.card_insert_of_notMem (by simp [(zj rot q7 q1 t₃).symm,
     (z2 rot q7 q1 t₃).symm,hne_rr.symm]),
     Finset.card_insert_of_notMem (by simp [zy rot q7 q1 t₃,hne_rr1.symm]),
     Finset.card_pair hne_rr2.symm]
   have heq_set : qd G w₂ = {t₃,rot t₃,rot.symm t₃,rot.symm (rot.symm t₃)} :=
    (Finset.eq_of_subset_of_card_le hsub4 (by rw[wu,hdeg_w2,hcard4])).symm
   have hp_in : p ∈ ({t₃,rot t₃,rot.symm t₃,rot.symm (rot.symm t₃)} : Finset G.Dart) := by
    rw[← heq_set];exact hp_mem
   simp only[_mN,_mS] at hp_in
   rcases hp_in with rfl | rfl | rfl | rfl
   . rw[hp_sz] at ht3_3;omega
   . rw[hp_sz] at hrot_t3_3;omega
   . rw[hp_sz] at hrots_t3_3;omega
   . exact hp_sz
  set x₂ := _fs rot (rot (rot e₂))
  set w₁ := x₂.fst
  have hx2_sz : _fz rot x₂ = 3 := by
   unfold x₂;rw[qo,qh,← ht3_rots,hrots_t3_3]
  have hfx2 : _fs rot x₂ = rot.symm t₃ := by
   have hfs : _fs rot (rot.symm t₃) = rot (rot e₂) := by
    rw[ht3_rots];change rot (rot e₂).symm.symm = rot (rot e₂);rw[SimpleGraph.Dart.symm_symm]
   have hcyc := qq rot (rot.symm t₃)
   rw[hrots_t3_3] at hcyc
   simpa[x₂,Function.iterate_succ_apply,hfs] using hcyc
  have hrot_x2_sz : _fz rot (rot x₂) = d := by
   rw[qh,← qz rot x₂,hfx2,hd_t3]
  have hrots_x2_eq : rot.symm x₂ = (rot (rot e₂)).symm := qz rot (rot (rot e₂))
  have hrot3_e2 : rot (rot (rot e₂)) = rot.symm e₂ := by
   have hcyc := zx rot q1 e₂
   rw[hdeg_e2] at hcyc
   calc
    rot (rot (rot e₂)) = rot.symm (rot (rot (rot (rot e₂)))) := (qD rot _).symm
    _ = rot.symm e₂ := congrArg rot.symm hcyc
  have hrots_x2_sz : _fz rot (rot.symm x₂) = 3 := by
   rw[hrots_x2_eq,← qh,hrot3_e2]
   change _fz rot (rot.symm (_fs rot e₁)) = 3
   rw[q8,he1_3]
  have hx1_eq : rot.symm x₂ = _fs rot (rot e₁) := by
   apply (_fs rot).injective
   have h1 : _fs rot (rot.symm x₂) = e₁.symm := by
    rw[hrots_x2_eq];change rot (rot (rot e₂)).symm.symm = e₁.symm
    rw[SimpleGraph.Dart.symm_symm,hrot3_e2,qz]
   have h2 : _fs rot (_fs rot (rot e₁)) = e₁.symm :=
    (zF rot q1 he1_3).2.2.1
   rw[h1,h2]
  have hrots2_x2_sz : _fz rot (rot.symm (rot.symm x₂)) = 7 := by
   rw[hx1_eq,qz,← qh,
    qH rot q1 (by rw[hLe1];rfl),
    q8,he0_7]
  have hsub_w1 : ({x₂,rot x₂,rot.symm x₂,rot.symm (rot.symm x₂)} : Finset G.Dart) ⊆ qd G w₁ := by
   intro y hy;simp only[_mN,_mS] at hy
   rcases hy with rfl | rfl | rfl | rfl
   . exact (q6 _ _).mpr rfl
   . exact (q6 _ _).mpr (qx rot q1 x₂)
   . exact (q6 _ _).mpr (qg rot q1 x₂)
   . exact (q6 _ _).mpr (by rw[qg rot q1,qg rot q1])
  have hle := wt rot qA w₁ hsub_w1
  have h12 : x₂ ≠ rot x₂ := fun h => by rw[h,hrot_x2_sz] at hx2_sz;omega
  have h13 : x₂ ≠ rot.symm x₂ := (z2 rot q7 q1 x₂).symm
  have h14 : x₂ ≠ rot.symm (rot.symm x₂) := fun h => by rw[h,hrots2_x2_sz] at hx2_sz;omega
  have h23 : rot x₂ ≠ rot.symm x₂ := fun h => by rw[h,hrots_x2_sz] at hrot_x2_sz;omega
  have h24 : rot x₂ ≠ rot.symm (rot.symm x₂) := fun h => by rw[h,hrots2_x2_sz] at hrot_x2_sz;omega
  have h34 : rot.symm x₂ ≠ rot.symm (rot.symm x₂) := fun h => by rw[h,hrots2_x2_sz] at hrots_x2_sz;omega
  rw[Finset.sum_insert (by simp [h12,h13,h14]),Finset.sum_insert (by simp [h23,h24]),
   Finset.sum_insert (by simp [h34]),Finset.sum_singleton,
   hx2_sz,hrot_x2_sz,hrots_x2_sz,hrots2_x2_sz] at hle
  have hid : (d : ℚ)⁻¹ <= (11 : ℚ)⁻¹ := qK (by omega : 0 < 11) hd11
  have hp := qv w₁
  linarith
 refine ⟨w₂,?_⟩
 have hst := qE jg (qc w₂)
 simp only[decide_eq_true hw2_cnt3,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  _bO,_bE] at hst
 have ht3_oppF : qM rot t₃ = F := by rw[ht3_opp];exact (q3 rot F e₂).mp he2F
 unfold qj;dsimp only
 rcases hst with (hTS | h33335) | h333d
 .
  rw[if_pos hTS]
  refine _mF.mpr ⟨_mB.mpr ⟨t₃,(q6 _ _).mpr rfl,?_⟩,Or.inr hN4041⟩
  rw[if_neg (by rw[ht3_3];decide : _fz rot t₃ ≠ 4),ht3_oppF];exact Finset.mem_singleton_self F
 .
  have hTSf : qL (q0 rot w₂) = false := by rw[h33335];decide
  rw[if_neg (by simp [hTSf]),h33335];dsimp only;unfold w0
  rw[if_pos ⟨rfl,rfl,rfl,rfl,rfl⟩]
  obtain ⟨p,hp_mem,hp5,_⟩ := qm rot w₂ 5 (by rw[h33335];decide)
  have hp_fst : p.fst = w₂ := (q6 w₂ p).mp hp_mem
  have hdeg5 : Nat.card (G.neighborSet w₂) = 5 := by rw[← zq,h33335];rfl
  have hsame : rot.SameCycle p t₃ := (q1 p t₃).mpr hp_fst
  obtain ⟨k,hk5,hk_eq⟩ : ∃ k < 5,rot^[k] p = t₃ := by
   obtain ⟨m,hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsame
   refine ⟨m % 5,Nat.mod_lt _ (by omega),?_⟩
   have hper : Function.Periodic (fun j => rot^[j] p) 5 := fun j => by
    dsimp only;rw[Function.iterate_add_apply,← hdeg5,← hp_fst,zx rot q1 p]
   have hmod : rot^[m % 5] p = rot^[m] p := by simpa using hper.map_mod_nat m
   rw[hmod];simpa[Equiv.Perm.coe_pow] using hm
  have hk0 : k ≠ 0 := by rintro rfl;simp at hk_eq;rw[hk_eq,ht3_3] at hp5;omega
  have hk1 : k ≠ 1 := by
   rintro rfl;simp only[Function.iterate_one] at hk_eq
   have : rot.symm t₃ = p := by rw[← hk_eq,qD]
   rw[this] at hrots_t3_3;omega
  have hk4 : k ≠ 4 := by
   rintro rfl
   have h5p : rot (rot^[4] p) = p := by
    have := zx rot q1 p;rw[hp_fst,hdeg5] at this
    simpa[Function.iterate_succ_apply'] using this
   rw[hk_eq] at h5p;rw[h5p] at hrot_t3_3;omega
  have hF4041b : (q4 rot F == 40) = true \/ (q4 rot F == 41) = true := by
   simp only[_bE];exact hN4041
  refine _mB.mpr ⟨p,_mF.mpr ⟨hp_mem,hp5⟩,?_⟩
  rcases (show k = 2 \/ k = 3 by omega) with rfl | rfl
  .
   apply Finset.mem_union_left
   have hf2 : qM rot (rot (rot p)) = F := by
    change qM rot (rot^[2] p) = F;rw[hk_eq,ht3_oppF]
   rw[hf2]
   have hcond : ((zp (q0 rot p.snd) && (q4 rot F == 11)) ||
     (q4 rot F == 40) || (q4 rot F == 41)) = true := by
    rcases hF4041b with h | h <;> simp [h]
   rw[if_pos hcond];exact Finset.mem_singleton_self F
  .
   apply Finset.mem_union_right
   have hf3 : qM rot (rot (rot (rot p))) = F := by
    change qM rot (rot^[3] p) = F;rw[hk_eq,ht3_oppF]
   rw[hf3]
   have hcond : ((zp (q0 rot (rot.symm p).snd) && (q4 rot F == 11)) ||
     (q4 rot F == 40) || (q4 rot F == 41)) = true := by
    rcases hF4041b with h | h <;> simp [h]
   rw[if_pos hcond];exact Finset.mem_singleton_self F
 .
  have hLw2_ex : ∃ d,5 <= d /\ d <= 10 /\ q0 rot w₂ = [3,3,3,d] := by
   cases hL : q0 rot w₂ with
   | nil => rw[hL] at h333d;simp at h333d
   | cons a L1 =>
    cases L1 with
    | nil => rw[hL] at h333d;simp at h333d
    | cons b L2 =>
     cases L2 with
     | nil => rw[hL] at h333d;simp at h333d
     | cons c L3 =>
      cases L3 with
      | nil => rw[hL] at h333d;simp at h333d
      | cons d L4 =>
       cases L4 with
       | nil =>
        rw[hL] at h333d
        have habc : a = 3 /\ b = 3 /\ c = 3 /\ 5 <= d := by
         rcases eq_or_ne a 3 with rfl | ha
         .
          rcases eq_or_ne b 3 with rfl | hb
          .
           rcases eq_or_ne c 3 with rfl | hc
           . exact ⟨rfl,rfl,rfl,of_decide_eq_true h333d⟩
           . exfalso;match c,hc,h333d with | 3,hc,_ => exact hc rfl
          . exfalso;match b,hb,h333d with | 3,hb,_ => exact hb rfl
         . exfalso;match a,ha,h333d with | 3,ha,_ => exact ha rfl
        obtain ⟨rfl,rfl,rfl,hd5⟩ := habc
        have hd10 : d <= 10 := by
         by_contra hgt;exact hw2_not_big d (by omega) hL
        exact ⟨d,hd5,hd10,rfl⟩
       | cons _ _ => rw[hL] at h333d;simp at h333d
  obtain ⟨d,hd5,hd10,hLw2⟩ := hLw2_ex
  have hTSf : qL (q0 rot w₂) = false := by
   rw[hLw2];unfold qL;simp;omega
  rw[if_neg (by simp [hTSf]),hLw2];dsimp only;unfold zl
  have hcntd : (q0 rot w₂).count d = 1 := by
   rw[hLw2];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
  obtain ⟨p,hp_mem,hp_sz,_⟩ := qm rot w₂ d hcntd
  have hp_fst : p.fst = w₂ := (q6 w₂ p).mp hp_mem
  have hdeg4 : Nat.card (G.neighborSet w₂) = 4 := by rw[← zq,hLw2];rfl
  have ht3_eq_p2 : rot (rot p) = t₃ := by
   have hsame : rot.SameCycle p t₃ := (q1 p t₃).mpr hp_fst
   obtain ⟨k,hk4,hk_eq⟩ : ∃ k < 4,rot^[k] p = t₃ := by
    obtain ⟨m,hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsame
    refine ⟨m % 4,Nat.mod_lt _ (by omega),?_⟩
    have hper : Function.Periodic (fun j => rot^[j] p) 4 := fun j => by
     dsimp only;rw[Function.iterate_add_apply,← hdeg4,← hp_fst,zx rot q1 p]
    have hmod : rot^[m % 4] p = rot^[m] p := by simpa using hper.map_mod_nat m
    rw[hmod];simpa[Equiv.Perm.coe_pow] using hm
   have hk0 : k ≠ 0 := by rintro rfl;simp at hk_eq;rw[hk_eq,ht3_3] at hp_sz;omega
   have hk1 : k ≠ 1 := by
    rintro rfl;simp only[Function.iterate_one] at hk_eq
    have : rot.symm t₃ = p := by rw[← hk_eq,qD]
    rw[this] at hrots_t3_3;omega
   have hk3 : k ≠ 3 := by
    rintro rfl
    have h4p : rot (rot^[3] p) = p := by
     have := zx rot q1 p;rw[hp_fst,hdeg4] at this
     simpa[Function.iterate_succ_apply'] using this
    rw[hk_eq] at h4p;rw[h4p] at hrot_t3_3;omega
   have hk2 : k = 2 := by omega
   subst hk2;exact hk_eq
  by_cases hd5eq : d = 5
  .
   subst hd5eq
   rw[if_pos ⟨rfl,rfl,rfl,rfl⟩]
   refine _mF.mpr ⟨_mI.mpr ⟨p,_mF.mpr ⟨hp_mem,hp_sz⟩,?_⟩,Or.inr hN4041⟩
   rw[ht3_eq_p2,ht3_oppF]
  .
   rw[if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl,rfl,by omega,hd10⟩]
   refine _mF.mpr ⟨_mI.mpr ⟨p,_mF.mpr ⟨hp_mem,hp_sz⟩,?_⟩,Or.inr hN4041⟩
   rw[ht3_eq_p2,ht3_oppF]
lemma wl (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  {F : qR rot} (hN4041 : q4 rot F = 40 \/ q4 rot F = 41) :
  0 <= qO rot (.face F) /\
  ((∃ v : Fin n,z5 rot v (.face F) ≠ 0) -> (11 : ℚ) / 1000 <= qO rot (.face F)) := by
 set N := q4 rot F
 have hF14 : 14 <= q4 rot F /\ q4 rot F <= 41 /\ q4 rot F ≠ 19 := by omega
 have hcardF : (q2 rot F).card = N := zH rot F
 have hp2_nn : ∀ v : Fin n,0 <= cv rot v * z9 rot v (.face F) := fun v =>
  (zU rot q7 q1 qA qv qc v hF14).1
 have hdart_tab : ∀ d ∈ q2 rot F,
   let L := q0 rot d.fst
   let w := cv rot d.fst * q5 rot d
   (L = [4,4,N] \/ L = [3,7,N] \/ L = [3,3,N] \/ L = [3,4,N] \/
    L = [3,5,N] \/ L = [3,6,N] \/ L = [3,3,3,N]) /\
   (L = [4,4,N] -> q5 rot d = 0) /\
   (L = [3,7,N] -> (N = 41 -> -(9 : ℚ) / 1000 <= w) /\ (N = 40 -> -(84 : ℚ) / 10000 <= w)) /\
   (L = [3,3,N] -> (181 : ℚ) / 1000 <= w) /\
   (L = [3,4,N] -> (49 : ℚ) / 1000 <= w) /\
   (L = [3,5,N] -> (48 : ℚ) / 1000 <= w) /\
   ((L = [3,6,N] \/ L = [3,3,3,N]) -> (148 : ℚ) / 10000 <= w) := by
  intro d hd
  have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hd]
  have hNmem : N ∈ q0 rot d.fst := (qu rot d.fst N).mpr ⟨d,rfl,hdN⟩
  have hNb : (N == 40 || N == 41) = true := by simp only[_bO,_bE];exact hN4041
  have ht := qE ys (qc d.fst)
  simp only[List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) N
    if !(3 ∈ q0 rot d.fst) then w == 0
    else if q0 rot d.fst == [3,7,41] then qp (q0 rot d.fst) w 84 (-9) 1000
    else if q0 rot d.fst == [3,7,40] then qp (q0 rot d.fst) w 84 (-84) 10000
    else if q0 rot d.fst == [3,3,N] then qp (q0 rot d.fst) w 84 181 1000
    else if q0 rot d.fst == [3,4,N] then qp (q0 rot d.fst) w 84 49 1000
    else if q0 rot d.fst == [3,5,N] then qp (q0 rot d.fst) w 84 48 1000
    else if q0 rot d.fst == [3,6,N] || q0 rot d.fst == [3,3,3,N] then
     qp (q0 rot d.fst) w 84 148 10000
    else false) = true := by
   have h1 : (q0 rot d.fst).all (fun k =>
     if !(k == 40 || k == 41) then true
     else
      let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) k
      if !(3 ∈ q0 rot d.fst) then w == 0
      else if q0 rot d.fst == [3,7,41] then qp (q0 rot d.fst) w 84 (-9) 1000
      else if q0 rot d.fst == [3,7,40] then qp (q0 rot d.fst) w 84 (-84) 10000
      else if q0 rot d.fst == [3,3,k] then qp (q0 rot d.fst) w 84 181 1000
      else if q0 rot d.fst == [3,4,k] then qp (q0 rot d.fst) w 84 49 1000
      else if q0 rot d.fst == [3,5,k] then qp (q0 rot d.fst) w 84 48 1000
      else if q0 rot d.fst == [3,6,k] || q0 rot d.fst == [3,3,3,k] then
       qp (q0 rot d.fst) w 84 148 10000
      else false) = true := by
    cases qk rot d.fst <;> cases qf rot d.fst
    . exact ht.1.1
    . exact ht.1.2
    . exact ht.2.1
    . exact ht.2.2
   have h2 := (List.all_eq_true.mp h1) N hNmem
   simp only[hNb,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h2;exact h2
  have hst := (List.all_eq_true.mp (qE jV (qc d.fst))) N hNmem
  have hNb2 : (jf N || N == 40 || N == 41) = true := by
   simp only[_bO,_bE]
   rcases hN4041 with h | h
   . left;right;exact h
   . right;exact h
  simp only[hNb2,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bA] at hst
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) N : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hdN];push_cast;ring
  have hclass : q0 rot d.fst = [4,4,N] \/ q0 rot d.fst = [3,7,N] \/ q0 rot d.fst = [3,3,N] \/
    q0 rot d.fst = [3,4,N] \/ q0 rot d.fst = [3,5,N] \/ q0 rot d.fst = [3,6,N] \/
    q0 rot d.fst = [3,3,3,N] := by
   by_cases h3 : 3 ∈ q0 rot d.fst
   .
    simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hts
    split_ifs at hts with c1 c2 c3 c4 c5 c6
    .
     right;left;have := _bE.mp c1;rcases hN4041 with h40 | h41
     . rw[h40] at hNmem;rw[this] at hNmem;simp at hNmem
     . rwa[h41]
    .
     right;left;have := _bE.mp c2;rcases hN4041 with h40 | h41
     . rwa[h40]
     . rw[h41] at hNmem;rw[this] at hNmem;simp at hNmem
    . right;right;left;exact _bE.mp c3
    . right;right;right;left;exact _bE.mp c4
    . right;right;right;right;left;exact _bE.mp c5
    .
     simp only[_bO,_bE] at c6
     rcases c6 with h | h
     . right;right;right;right;right;left;exact h
     . right;right;right;right;right;right;exact h
   .
    left
    have hst1 := hst.1
    simp only[decide_eq_false h3,Bool.not_false,↓reduceIte,hNb,_bE] at hst1
    exact hst1
  refine ⟨hclass,?_,?_,?_,?_,?_,?_⟩
  .
   intro hL
   have h3n : 3 ∉ q0 rot d.fst := by rw[hL];simp;omega
   simp only[decide_eq_false h3n,Bool.not_false,↓reduceIte,_bE] at hts
   have h0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) N = 0 := by
    exact_mod_cast hts
   unfold q5 zk;rw[hdN,h0];simp
  .
   intro hL
   have h3 : 3 ∈ q0 rot d.fst := by rw[hL];simp
   constructor
   .
    intro h41
    have hbeq : (q0 rot d.fst == [3,7,41]) = true := _bE.mpr (by rw[hL,h41])
    simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hbeq,↓reduceIte] at hts
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at this ⊢;exact this
   .
    intro h40
    have hbeq1 : (q0 rot d.fst == [3,7,41]) = false := beq_eq_false_iff_ne.mpr (by rw[hL,h40];decide)
    have hbeq2 : (q0 rot d.fst == [3,7,40]) = true := _bE.mpr (by rw[hL,h40])
    simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hbeq1,hbeq2,↓reduceIte] at hts
    have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hL
   have h3 : 3 ∈ q0 rot d.fst := by rw[hL];simp
   have hne1 : (q0 rot d.fst == [3,7,41]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hne2 : (q0 rot d.fst == [3,7,40]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hbeq : (q0 rot d.fst == [3,3,N]) = true := _bE.mpr hL
   simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hne1,hne2,hbeq,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hL
   have h3 : 3 ∈ q0 rot d.fst := by rw[hL];simp
   have hne1 : (q0 rot d.fst == [3,7,41]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hne2 : (q0 rot d.fst == [3,7,40]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hne3 : (q0 rot d.fst == [3,3,N]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hbeq : (q0 rot d.fst == [3,4,N]) = true := _bE.mpr hL
   simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hne1,hne2,hne3,hbeq,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hL
   have h3 : 3 ∈ q0 rot d.fst := by rw[hL];simp
   have hne1 : (q0 rot d.fst == [3,7,41]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hne2 : (q0 rot d.fst == [3,7,40]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hne3 : (q0 rot d.fst == [3,3,N]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hne4 : (q0 rot d.fst == [3,4,N]) = false := beq_eq_false_iff_ne.mpr (by rw[hL];simp)
   have hbeq : (q0 rot d.fst == [3,5,N]) = true := _bE.mpr hL
   simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hne1,hne2,hne3,hne4,hbeq,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
  .
   intro hL
   have h3 : 3 ∈ q0 rot d.fst := by rcases hL with h | h <;> (rw[h];simp)
   have hne1 : (q0 rot d.fst == [3,7,41]) = false := beq_eq_false_iff_ne.mpr (by rcases hL with h | h <;> (rw[h];simp))
   have hne2 : (q0 rot d.fst == [3,7,40]) = false := beq_eq_false_iff_ne.mpr (by rcases hL with h | h <;> (rw[h];simp))
   have hne3 : (q0 rot d.fst == [3,3,N]) = false := beq_eq_false_iff_ne.mpr (by rcases hL with h | h <;> (rw[h];simp))
   have hne4 : (q0 rot d.fst == [3,4,N]) = false := beq_eq_false_iff_ne.mpr (by rcases hL with h | h <;> (rw[h];simp))
   have hne5 : (q0 rot d.fst == [3,5,N]) = false := beq_eq_false_iff_ne.mpr (by rcases hL with h | h <;> (rw[h];simp))
   have hbeq : (q0 rot d.fst == [3,6,N] || q0 rot d.fst == [3,3,3,N]) = true := by
    simp only[_bO,_bE];exact hL
   simp only[decide_eq_true h3,Bool.not_true,Bool.false_eq_true,hne1,hne2,hne3,hne4,hne5,hbeq,↓reduceIte] at hts
   have := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at this ⊢;exact this
 set E3 := (q2 rot F).filter (fun e => _fz rot (rot e) = 3)
 have hsum_p1 : ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d =
   ∑ e ∈ E3,(zc rot e + zm rot (_fs rot e)) := by
  apply wU
  intro d hd h1 h2
  have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hd]
  by_cases h3 : 3 ∈ q0 rot d.fst
  .
   rcases wz rot q7 q1 qc hF14 hdN h3 with h | h
   . exact absurd h h1
   . exact absurd h h2
  .
   rcases (hdart_tab d hd).1 with h | h | h | h | h | h | h
   . exact (hdart_tab d hd).2.1 h
   all_goals (exfalso;apply h3;rw[h];simp)
 by_cases hE3 : E3.Nonempty
 ·
  set E3_spec := E3.filter (fun e =>
   (q0 rot e.fst = [3,7,N] /\ (q0 rot (_fs rot e).fst = [3,7,N] \/
    q0 rot (_fs rot e).fst = [3,6,N])) \/
   (q0 rot e.fst = [3,6,N] /\ q0 rot (_fs rot e).fst = [3,7,N]))
  have hapex_spec : ∀ e ∈ E3_spec,
    (q0 rot (qQ rot e).fst = [3,6,7] \/ q0 rot (qQ rot e).fst = [3,7,7]) /\
    (109 : ℚ) / 1000 <= cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) := by
   intro e he
   obtain ⟨heE3,hcond⟩ := _mF.mp he
   obtain ⟨heF,he3⟩ := _mF.mp heE3
   have heN : _fz rot e = N := by rw[← qa,(q3 rot F e).mp heF]
   have hwL : q0 rot (qQ rot e).fst = [3,6,7] \/ q0 rot (qQ rot e).fst = [3,7,7] := by
    rcases hcond with ⟨h1,h2 | h2⟩ | ⟨h1,h2⟩
    .
     right;simpa using wJ rot q7 q1 qA qv hF14.1 heN he3
      (by omega) (by omega) (Or.inl le_rfl) (by omega) (by omega) h1 h2
    .
     left;simpa using wJ rot q7 q1 qA qv hF14.1 heN he3
      (by omega) (by omega) (Or.inl le_rfl) (by omega) (by omega) h1 h2
    .
     left;simpa using wJ rot q7 q1 qA qv hF14.1 heN he3
      (by omega) (by omega) (Or.inr le_rfl) (by omega) (by omega) h1 h2
   refine ⟨hwL,?_⟩
   set w := (qQ rot e).fst
   have hmem_sp : F ∈ qj rot w := by
    unfold qj;dsimp only
    have hTSf : qL (q0 rot w) = false := by
     rcases hwL with h | h <;> (rw[h];decide)
    rw[if_neg (by simp [hTSf])]
    rcases hwL with h | h
    .
     rw[h];dsimp only;unfold zo
     rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl,rfl⟩]
     refine _mF.mpr ⟨_mI.mpr ⟨qQ rot e,?_,?_⟩,hN4041⟩
     . exact _mF.mpr ⟨(q6 _ _).mpr rfl,(zF rot q1 he3).2.1⟩
     . rw[(zF rot q1 he3).2.2.2.1];exact (q3 rot F e).mp heF
    .
     rw[h];dsimp only;unfold zo
     rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos ⟨rfl,by omega,by omega,by omega⟩]
     refine _mF.mpr ⟨_mI.mpr ⟨qQ rot e,?_,?_⟩,hF14⟩
     . exact _mF.mpr ⟨(q6 _ _).mpr rfl,(zF rot q1 he3).2.1⟩
     . rw[(zF rot q1 he3).2.2.2.1];exact (q3 rot F e).mp heF
   rw[wm rot q7 q1 qA qv (qc w) F,if_pos hmem_sp]
   have hsp_f : qf rot w = false := by
    unfold qf;rcases hwL with h | h <;> simp [h]
   have hs := (_bA _ _).mp (qE wR (qc w))
   have hcv : qp (q0 rot w) (qY (q0 rot w) false : ℤ) 84 109 1000 = true := by
    have hbeq : (q0 rot w == [3,6,7] || q0 rot w == [3,7,7]) = true := by
     simp only[_bO,_bE];exact hwL
    have hc := hs.2;simp only[hbeq,↓reduceIte] at hc;exact hc
   have hge := ql rot w (qc w) (by omega) (by omega) hcv
   unfold qW;rw[hsp_f]
   have hcomm : ((qY (q0 rot w) false : ℚ) / 84) * cv rot w =
     cv rot w * ((qY (q0 rot w) false : ℚ) / 84) := mul_comm _ _
   rw[← hcomm];norm_num at hge ⊢;exact hge
  have hapex_inj : Set.InjOn (fun e => (qQ rot e).fst) (E3_spec : Set G.Dart) := by
   intro e₁ he₁ e₂ he₂ heq
   obtain ⟨hL1,_⟩ := hapex_spec e₁ he₁
   have he1_3 : _fz rot (rot e₁) = 3 := (_mF.mp (_mF.mp he₁).1).2
   have he2_3 : _fz rot (rot e₂) = 3 := (_mF.mp (_mF.mp he₂).1).2
   have hcnt3 : (q0 rot (qQ rot e₁).fst).count 3 = 1 := by
    rcases hL1 with h | h <;> (rw[h];decide)
   have ht_eq : qQ rot e₁ = qQ rot e₂ :=
    qF rot hcnt3 rfl heq.symm
     (zF rot q1 he1_3).2.1 (zF rot q1 he2_3).2.1
   exact rot.injective ((_fs rot).injective ht_eq)
  set lcon : G.Dart -> ℚ := fun e =>
   zc rot e + zm rot (_fs rot e) +
    if e ∈ E3_spec then cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) else 0
  have hE3_spec_sub : E3_spec ⊆ E3 := Finset.filter_subset _ _
  have hcf_ge_lcon : ∑ e ∈ E3,lcon e <= qO rot (.face F) := by
   have hp2_ge : ∑ e ∈ E3_spec,cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) <=
     ∑ v : Fin n,cv rot v * z9 rot v (.face F) := by
    rw[← Finset.sum_image (f := fun v => cv rot v * z9 rot v (.face F)) (fun x hx y hy h => hapex_inj hx hy h)]
    exact Finset.sum_le_univ_sum_of_nonneg hp2_nn
   rw[zv,hsum_p1]
   dsimp only[lcon]
   rw[Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hE3_spec_sub]
   linarith
  have hshare_lb : ∀ d ∈ q2 rot F,
    (_fz rot (rot d) = 3 ->
     -(9 : ℚ) / 1000 <= zc rot d /\
     (q0 rot d.fst ≠ [3,7,N] -> (74 : ℚ) / 10000 <= zc rot d) /\
     (q0 rot d.fst = [3,3,N] -> (181 : ℚ) / 2000 <= zc rot d) /\
     (q0 rot d.fst = [3,4,N] -> (49 : ℚ) / 1000 <= zc rot d) /\
     (q0 rot d.fst = [3,5,N] -> (48 : ℚ) / 1000 <= zc rot d)) /\
    (_fz rot (rot.symm d) = 3 ->
     -(9 : ℚ) / 1000 <= zm rot d /\
     (q0 rot d.fst ≠ [3,7,N] -> (74 : ℚ) / 10000 <= zm rot d) /\
     (q0 rot d.fst = [3,3,N] -> (181 : ℚ) / 2000 <= zm rot d) /\
     (q0 rot d.fst = [3,4,N] -> (49 : ℚ) / 1000 <= zm rot d) /\
     (q0 rot d.fst = [3,5,N] -> (48 : ℚ) / 1000 <= zm rot d)) := by
   intro d hd
   have htab := hdart_tab d hd
   have hw_37 : q0 rot d.fst = [3,7,N] -> -(9 : ℚ) / 1000 <= cv rot d.fst * q5 rot d := fun hL => by
    rcases hN4041 with h40 | h41
    . linarith [(htab.2.2.1 hL).2 h40]
    . exact (htab.2.2.1 hL).1 h41
   have hw_ge148 : 3 ∈ q0 rot d.fst -> q0 rot d.fst ≠ [3,7,N] ->
     (148 : ℚ) / 10000 <= cv rot d.fst * q5 rot d := fun h3 hne => by
    rcases htab.1 with h | h | h | h | h | h | h
    . exfalso;rw[h] at h3;simp at h3;omega
    . exact absurd h hne
    . linarith [htab.2.2.2.1 h]
    . linarith [htab.2.2.2.2.1 h]
    . linarith [htab.2.2.2.2.2.1 h]
    . exact htab.2.2.2.2.2.2 (Or.inl h)
    . exact htab.2.2.2.2.2.2 (Or.inr h)
   have hcnt1 : ∀ {a : ℕ},a ≠ 3 -> q0 rot d.fst = [3,a,N] -> (q0 rot d.fst).count 3 = 1 := fun ha hL => by
    rw[hL];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
   constructor
   .
    intro h3
    have h3mem : 3 ∈ q0 rot d.fst := by rw[← h3];exact zz rot q1 d
    refine ⟨?_,?_,?_,?_,?_⟩
    .
     by_cases h37 : q0 rot d.fst = [3,7,N]
     .
      have hnot := ze rot q7 q1 d (hcnt1 (by omega) h37)
      unfold zc;rw[if_pos h3,if_neg (fun h => hnot ⟨h3,h⟩)];exact hw_37 h37
     . have := hw_ge148 h3mem h37;unfold zc;rw[if_pos h3];split_ifs <;> linarith
    . intro hne;have := hw_ge148 h3mem hne;unfold zc;rw[if_pos h3];split_ifs <;> linarith
    . intro h33;have := htab.2.2.2.1 h33;unfold zc;rw[if_pos h3];split_ifs <;> linarith
    .
     intro h34
     have hnot := ze rot q7 q1 d (hcnt1 (by omega) h34)
     unfold zc;rw[if_pos h3,if_neg (fun h => hnot ⟨h3,h⟩)];exact htab.2.2.2.2.1 h34
    .
     intro h35
     have hnot := ze rot q7 q1 d (hcnt1 (by omega) h35)
     unfold zc;rw[if_pos h3,if_neg (fun h => hnot ⟨h3,h⟩)];exact htab.2.2.2.2.2.1 h35
   .
    intro h3
    have h3mem : 3 ∈ q0 rot d.fst := by rw[← h3];exact z3 rot q1 d
    refine ⟨?_,?_,?_,?_,?_⟩
    .
     by_cases h37 : q0 rot d.fst = [3,7,N]
     .
      have hnot := ze rot q7 q1 d (hcnt1 (by omega) h37)
      unfold zm;rw[if_pos h3,if_neg (fun h => hnot ⟨h,h3⟩)];exact hw_37 h37
     . have := hw_ge148 h3mem h37;unfold zm;rw[if_pos h3];split_ifs <;> linarith
    . intro hne;have := hw_ge148 h3mem hne;unfold zm;rw[if_pos h3];split_ifs <;> linarith
    . intro h33;have := htab.2.2.2.1 h33;unfold zm;rw[if_pos h3];split_ifs <;> linarith
    .
     intro h34
     have hnot := ze rot q7 q1 d (hcnt1 (by omega) h34)
     unfold zm;rw[if_pos h3,if_neg (fun h => hnot ⟨h,h3⟩)];exact htab.2.2.2.2.1 h34
    .
     intro h35
     have hnot := ze rot q7 q1 d (hcnt1 (by omega) h35)
     unfold zm;rw[if_pos h3,if_neg (fun h => hnot ⟨h,h3⟩)];exact htab.2.2.2.2.2.1 h35
  have hsp_nn_of : ∀ e : G.Dart,
    0 <= if e ∈ E3_spec then cv rot (qQ rot e).fst * z9 rot (qQ rot e).fst (.face F) else 0 := fun e => by
   split_ifs with hsp
   . linarith [(hapex_spec e hsp).2]
   . rfl
  have hlcon_lb : ∀ e ∈ E3,-(16 : ℚ) / 10000 <= lcon e := by
   intro e heE3
   obtain ⟨heF,he3⟩ := _mF.mp heE3
   set w := _fs rot e
   have hwF : w ∈ q2 rot F := q9 rot F heF
   have hw3 : _fz rot (rot.symm w) = 3 := by rw[q8,he3]
   dsimp only[lcon]
   by_cases h1 : q0 rot e.fst = [3,7,N]
   .
    by_cases h2 : q0 rot w.fst = [3,7,N]
    .
     have hsp : e ∈ E3_spec := _mF.mpr ⟨heE3,Or.inl ⟨h1,Or.inl h2⟩⟩
     rw[if_pos hsp]
     linarith [(hshare_lb e heF).1 he3 |>.1,(hshare_lb w hwF).2 hw3 |>.1,(hapex_spec e hsp).2]
    . linarith [(hshare_lb e heF).1 he3 |>.1,(hshare_lb w hwF).2 hw3 |>.2.1 h2,hsp_nn_of e]
   . linarith [(hshare_lb e heF).1 he3 |>.2.1 h1,(hshare_lb w hwF).2 hw3 |>.1,hsp_nn_of e]
  have hE3_le41 : E3.card <= 41 := by
   have : E3.card <= (q2 rot F).card := Finset.card_le_card (Finset.filter_subset _ _)
   omega
  have hwin_of_subset : ∀ S ⊆ E3,(77 : ℚ) / 1000 <= ∑ e ∈ S,lcon e -> (11 : ℚ) / 1000 <= qO rot (.face F) := by
   intro S hSE3 hSge
   have hrest : -(656 : ℚ) / 10000 <= ∑ e ∈ E3 \ S,lcon e := by
    have hcard_le : (E3 \ S).card <= 41 := (Finset.card_le_card Finset.sdiff_subset).trans hE3_le41
    have hQ : ((E3 \ S).card : ℚ) <= 41 := by exact_mod_cast hcard_le
    calc
     -(656 : ℚ) / 10000 <= -(16 : ℚ) / 10000 * ((E3 \ S).card : ℚ) := by linarith
     _ = ∑ _e ∈ E3 \ S,(-(16 : ℚ) / 10000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
     _ <= ∑ e ∈ E3 \ S,lcon e := Finset.sum_le_sum fun e he => hlcon_lb e (Finset.mem_sdiff.mp he).1
   have hsplit : ∑ e ∈ E3,lcon e = (∑ e ∈ S,lcon e) + (∑ e ∈ E3 \ S,lcon e) := by
    rw[← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hSE3]
   linarith
  have hge11 : (11 : ℚ) / 1000 <= qO rot (.face F) := by
   by_cases hCase1 : E3_spec.Nonempty
   .
    obtain ⟨e,hesp⟩ := hCase1
    have heE3 : e ∈ E3 := (_mF.mp hesp).1
    obtain ⟨heF,he3⟩ := _mF.mp heE3
    have hwF := q9 rot F heF
    have hw3 : _fz rot (rot.symm (_fs rot e)) = 3 := by rw[q8,he3]
    apply hwin_of_subset {e} (Finset.singleton_subset_iff.mpr heE3)
    rw[Finset.sum_singleton];dsimp only[lcon];rw[if_pos hesp]
    linarith [(hshare_lb e heF).1 he3 |>.1,(hshare_lb _ hwF).2 hw3 |>.1,(hapex_spec e hesp).2]
   by_cases hCase2 : ∃ d ∈ q2 rot F,q0 rot d.fst = [3,3,N]
   .
    obtain ⟨d,hdF,hL33⟩ := hCase2
    have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hdF]
    have hr := qe rot q7 q1 hL33
    have hd3 : _fz rot (rot d) = 3 := by
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩ <;> omega
    have hdE3 : d ∈ E3 := _mF.mpr ⟨hdF,hd3⟩
    have hwF := q9 rot F hdF
    have hw3 : _fz rot (rot.symm (_fs rot d)) = 3 := by rw[q8,hd3]
    apply hwin_of_subset {d} (Finset.singleton_subset_iff.mpr hdE3)
    rw[Finset.sum_singleton];dsimp only[lcon]
    linarith [(hshare_lb d hdF).1 hd3 |>.2.2.1 hL33,(hshare_lb _ hwF).2 hw3 |>.1,hsp_nn_of d]
   by_cases hCase3 : ∃ d ∈ q2 rot F,_fz rot (rot d) = 5
   .
    obtain ⟨d,hdF,hd5⟩ := hCase3
    have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hdF]
    have h5_1 : 5 ∈ q0 rot d.fst := by rw[← hd5];exact zz rot q1 d
    have hL1 : q0 rot d.fst = [3,5,N] := by
     rcases (hdart_tab d hdF).1 with h | h | h | h | h | h | h
     . exact absurd h5_1 (by rw[h];simp;omega)
     . exact absurd h5_1 (by rw[h];simp;omega)
     . exact absurd h5_1 (by rw[h];simp;omega)
     . exact absurd h5_1 (by rw[h];simp;omega)
     . exact h
     . exact absurd h5_1 (by rw[h];simp;omega)
     . exact absurd h5_1 (by rw[h];simp;omega)
    set w := _fs rot d
    have hwF : w ∈ q2 rot F := q9 rot F hdF
    have hwN : _fz rot w = N := by rw[qo,hdN]
    have hw5_in : _fz rot (rot.symm w) = 5 := by rw[q8,hd5]
    have h5_2 : 5 ∈ q0 rot w.fst := by rw[← hw5_in];exact z3 rot q1 w
    have hL2 : q0 rot w.fst = [3,5,N] := by
     rcases (hdart_tab w hwF).1 with h | h | h | h | h | h | h
     . exact absurd h5_2 (by rw[h];simp;omega)
     . exact absurd h5_2 (by rw[h];simp;omega)
     . exact absurd h5_2 (by rw[h];simp;omega)
     . exact absurd h5_2 (by rw[h];simp;omega)
     . exact h
     . exact absurd h5_2 (by rw[h];simp;omega)
     . exact absurd h5_2 (by rw[h];simp;omega)
    have hd_in3 : _fz rot (rot.symm d) = 3 := by
     have hr := qe rot q7 q1 hL1
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
    have hw_out3 : _fz rot (rot w) = 3 := by
     have hr := qe rot q7 q1 hL2
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
    set e₁ := (_fs rot).symm d
    have he1F : e₁ ∈ q2 rot F := qn rot F hdF
    have he1_3 : _fz rot (rot e₁) = 3 := by rw[qw,hd_in3]
    have he1E3 : e₁ ∈ E3 := _mF.mpr ⟨he1F,he1_3⟩
    have he2E3 : w ∈ E3 := _mF.mpr ⟨hwF,hw_out3⟩
    have hne12 : e₁ ≠ w := by
     intro h
     have h2 : (_fs rot)^[2] e₁ = (_fs rot)^[0] e₁ := by
      change _fs rot (_fs rot e₁) = e₁
      rw[qs (_fs rot) d];exact h.symm
     have he1N : _fz rot e₁ = N := by rw[← qa,(q3 rot F e₁).mp he1F]
     have := qB rot e₁ (i := 2) (j := 0) (by omega) (by omega) h2
     omega
    apply hwin_of_subset {e₁,w} (by intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption)
    rw[Finset.sum_pair hne12];dsimp only[lcon]
    have hfe1 : _fs rot e₁ = d := qs (_fs rot) d
    have hfwF := q9 rot F hwF
    have hfw3 : _fz rot (rot.symm (_fs rot w)) = 3 := by rw[q8,hw_out3]
    rw[hfe1]
    linarith [(hshare_lb e₁ he1F).1 he1_3 |>.1,(hshare_lb d hdF).2 hd_in3 |>.2.2.2.2 hL1,
     (hshare_lb w hwF).1 hw_out3 |>.2.2.2.2 hL2,(hshare_lb _ hfwF).2 hfw3 |>.1,hsp_nn_of e₁,hsp_nn_of w]
   by_cases hCase4 : ∃ d ∈ q2 rot F,_fz rot (rot d) = 4
   .
    set S4 := (q2 rot F).filter (fun e => _fz rot (rot e) = 4)
    have hS4_ne : S4.Nonempty := by obtain ⟨d,hdF,hd4⟩ := hCase4;exact ⟨d,_mF.mpr ⟨hdF,hd4⟩⟩
    have hS4_lt : S4.card < N := by
     obtain ⟨e₀,he₀⟩ := hE3
     have he₀F : e₀ ∈ q2 rot F := (_mF.mp he₀).1
     have he₀3 : _fz rot (rot e₀) = 3 := (_mF.mp he₀).2
     have hss : S4 ⊂ q2 rot F :=
      lt_of_le_of_ne (Finset.filter_subset _ _) fun h => by
       have : e₀ ∈ S4 := h ▸ he₀F;have := (_mF.mp this).2;omega
     rw[← hcardF];exact Finset.card_lt_card hss
    obtain ⟨d₀,hd₀S⟩ := hS4_ne
    have hd₀F : d₀ ∈ q2 rot F := (_mF.mp hd₀S).1
    have hd₀N : _fz rot d₀ = N := by rw[← qa,(q3 rot F d₀).mp hd₀F]
    have hex_fwd : ∃ d₂ ∈ S4,_fs rot d₂ ∉ S4 := by
     by_contra hno;push Not at hno
     have hall : ∀ k,(_fs rot)^[k] d₀ ∈ S4 := fun k => by
      induction k with | zero => simpa using hd₀S | succ k ih => simpa[Function.iterate_succ_apply'] using hno _ ih
     have hsub : (Finset.range N).image (fun k => (_fs rot)^[k] d₀) ⊆ S4 := by
      intro x hx;obtain ⟨k,_,rfl⟩ := _mI.mp hx;exact hall k
     have hinj : Set.InjOn (fun k => (_fs rot)^[k] d₀) (Finset.range N) := fun i hi j hj hij =>
      qB rot d₀ (by rw[hd₀N];exact _mR.mp hi)
       (by rw[hd₀N];exact _mR.mp hj) hij
     have hc := Finset.card_le_card hsub;rw[Finset.card_image_of_injOn hinj,Finset.card_range] at hc;omega
    have hex_bwd : ∃ d₁ ∈ S4,(_fs rot).symm d₁ ∉ S4 := by
     by_contra hno;push Not at hno
     have himg_eq : S4.image (⇑(_fs rot).symm) = S4 :=
      Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨y,hy,rfl⟩ := _mI.mp hx;exact hno y hy)
       (by rw[Finset.card_image_of_injective S4 (_fs rot).symm.injective])
     have hfwd : ∀ d ∈ S4,_fs rot d ∈ S4 := fun d hd => by
      have : d ∈ S4.image (⇑(_fs rot).symm) := himg_eq.symm ▸ hd
      obtain ⟨y,hy,hyEq⟩ := _mI.mp this
      rw[show _fs rot d = y by rw[← hyEq,qs]];exact hy
     obtain ⟨d₂,hd₂,hnot⟩ := hex_fwd;exact hnot (hfwd d₂ hd₂)
    obtain ⟨d₁,hd1S,hpd1⟩ := hex_bwd
    obtain ⟨d₂,hd2S,hfd2⟩ := hex_fwd
    obtain ⟨hd1F,hd1_4⟩ := _mF.mp hd1S
    obtain ⟨hd2F,hd2_4⟩ := _mF.mp hd2S
    have hd1N : _fz rot d₁ = N := by rw[← qa,(q3 rot F d₁).mp hd1F]
    have hd2N : _fz rot d₂ = N := by rw[← qa,(q3 rot F d₂).mp hd2F]
    have h1_not4 : _fz rot (rot.symm d₁) ≠ 4 := fun h4 =>
     hpd1 (_mF.mpr ⟨qn rot F hd1F,
      by rw[qw,h4]⟩)
    have hL1 : q0 rot d₁.fst = [3,4,N] := by
     have h4m : 4 ∈ q0 rot d₁.fst := by rw[← hd1_4];exact zz rot q1 d₁
     rcases (hdart_tab d₁ hd1F).1 with h | h | h | h | h | h | h
     .
      exfalso;have hr := qe rot q7 q1 h
      rcases hr with ⟨h0,_⟩ | ⟨h0,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
     . exact absurd h4m (by rw[h];simp;omega)
     . exact absurd h4m (by rw[h];simp;omega)
     . exact h
     . exact absurd h4m (by rw[h];simp;omega)
     . exact absurd h4m (by rw[h];simp;omega)
     . exact absurd h4m (by rw[h];simp;omega)
    have hd1_in3 : _fz rot (rot.symm d₁) = 3 := by
     have hr := qe rot q7 q1 hL1
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
    set e₁ := (_fs rot).symm d₁
    have he1F : e₁ ∈ q2 rot F := qn rot F hd1F
    have he1_3 : _fz rot (rot e₁) = 3 := by rw[qw,hd1_in3]
    have he1E3 : e₁ ∈ E3 := _mF.mpr ⟨he1F,he1_3⟩
    set e₂ := _fs rot d₂
    have he2F : e₂ ∈ q2 rot F := q9 rot F hd2F
    have he2N : _fz rot e₂ = N := by rw[qo,hd2N]
    have he2_in4 : _fz rot (rot.symm e₂) = 4 := by rw[q8,hd2_4]
    have h2_not4 : _fz rot (rot e₂) ≠ 4 := fun h4 => hfd2 (_mF.mpr ⟨he2F,h4⟩)
    have hL2 : q0 rot e₂.fst = [3,4,N] := by
     have h4m : 4 ∈ q0 rot e₂.fst := by rw[← he2_in4];exact z3 rot q1 e₂
     rcases (hdart_tab e₂ he2F).1 with h | h | h | h | h | h | h
     .
      exfalso;have hr := qe rot q7 q1 h
      rcases hr with ⟨h0,_⟩ | ⟨h0,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
     . exact absurd h4m (by rw[h];simp;omega)
     . exact absurd h4m (by rw[h];simp;omega)
     . exact h
     . exact absurd h4m (by rw[h];simp;omega)
     . exact absurd h4m (by rw[h];simp;omega)
     . exact absurd h4m (by rw[h];simp;omega)
    have he2_out3 : _fz rot (rot e₂) = 3 := by
     have hr := qe rot q7 q1 hL2
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
    have he2E3 : e₂ ∈ E3 := _mF.mpr ⟨he2F,he2_out3⟩
    have hfe1 : _fs rot e₁ = d₁ := qs (_fs rot) d₁
    by_cases heq12 : e₁ = e₂
    .
     apply hwin_of_subset {e₁} (Finset.singleton_subset_iff.mpr he1E3)
     rw[Finset.sum_singleton];dsimp only[lcon]
     rw[hfe1]
     have hL1' : q0 rot e₁.fst = [3,4,N] := by rw[heq12];exact hL2
     linarith [(hshare_lb e₁ he1F).1 he1_3 |>.2.2.2.1 hL1',(hshare_lb d₁ hd1F).2 hd1_in3 |>.2.2.2.1 hL1,hsp_nn_of e₁]
    .
     apply hwin_of_subset {e₁,e₂} (by intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption)
     rw[Finset.sum_pair heq12];dsimp only[lcon]
     have hfe2F := q9 rot F he2F
     have hfe2_3 : _fz rot (rot.symm (_fs rot e₂)) = 3 := by rw[q8,he2_out3]
     rw[hfe1]
     linarith [(hshare_lb e₁ he1F).1 he1_3 |>.1,(hshare_lb d₁ hd1F).2 hd1_in3 |>.2.2.2.1 hL1,
      (hshare_lb e₂ he2F).1 he2_out3 |>.2.2.2.1 hL2,(hshare_lb _ hfe2F).2 hfe2_3 |>.1,hsp_nn_of e₁,hsp_nn_of e₂]
   push Not at hCase2 hCase3 hCase4
   have hE3_spec_empty : E3_spec = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCase1
   have honly3 : ∀ d ∈ q2 rot F,
     q0 rot d.fst = [3,7,N] \/ q0 rot d.fst = [3,6,N] \/ q0 rot d.fst = [3,3,3,N] := by
    intro d hdF
    have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hdF]
    rcases (hdart_tab d hdF).1 with h | h | h | h | h | h | h
    .
     exfalso;have hr := qe rot q7 q1 h
     rcases hr with ⟨h0,_⟩ | ⟨h0,_⟩ | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩ <;> (try omega)
     . exact hCase4 d hdF h1
     . exact hCase4 d hdF h1
    . exact Or.inl h
    . exact absurd h (hCase2 d hdF)
    .
     exfalso;have hr := qe rot q7 q1 h
     rcases hr with ⟨h0,_⟩ | ⟨h0,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> (try omega)
     .
      exact hCase4 ((_fs rot).symm d) (qn rot F hdF)
       (by rw[qw,h2])
     . exact hCase4 d hdF h1
    .
     exfalso;have hr := qe rot q7 q1 h
     rcases hr with ⟨h0,_⟩ | ⟨h0,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> (try omega)
     .
      exact hCase3 ((_fs rot).symm d) (qn rot F hdF)
       (by rw[qw,h2])
     . exact hCase3 d hdF h1
    . exact Or.inr (Or.inl h)
    . exact Or.inr (Or.inr h)
   set L7 := (q2 rot F).filter (fun e => _fz rot (rot e) = 7)
   set Ad := (q2 rot F).filter (fun d => q0 rot d.fst = [3,7,N])
   let P7 : ℕ -> Prop := fun k => k = 7
   have hP7_disj : ∀ d ∈ q2 rot F,¬(P7 (_fz rot (rot d)) /\ P7 (_fz rot (rot.symm d))) := by
    intro d hdF ⟨h1,h2⟩
    have hcnt := qt rot q7 q1 d h1 h2
    rcases honly3 d hdF with h | h | h <;> (rw[h] at hcnt;simp only[List.count_cons,List.count_nil,_bE] at hcnt;split_ifs at hcnt <;> omega)
   have hAd_eq : Ad = (q2 rot F).filter (fun d => P7 (_fz rot (rot d)) \/ P7 (_fz rot (rot.symm d))) := by
    ext d;simp only[Ad,_mF]
    constructor
    .
     rintro ⟨hdF,hL⟩;refine ⟨hdF,?_⟩
     have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hdF]
     have hr := qe rot q7 q1 hL
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
     . omega
     . omega
     . right;exact h2
     . left;exact h1
    .
     rintro ⟨hdF,hP⟩;refine ⟨hdF,?_⟩
     have h7m : 7 ∈ q0 rot d.fst := by
      rcases hP with h1 | h2
      . rw[← h1];exact zz rot q1 d
      . rw[← h2];exact z3 rot q1 d
     rcases honly3 d hdF with h | h | h
     . exact h
     . exfalso;rw[h] at h7m;simp at h7m;omega
     . exfalso;rw[h] at h7m;simp at h7m;omega
   have hAd_card : Ad.card = 2 * L7.card := by
    rw[hAd_eq,zi rot F P7 hP7_disj]
    congr 2;ext d;simp [L7,P7]
   have hAd_sub : Ad ⊆ q2 rot F := Finset.filter_subset _ _
   have hnonAd_card : (q2 rot F \ Ad).card = N - Ad.card := by
    have := Finset.card_sdiff_add_card_eq_card hAd_sub;omega
   have hAd_leN : Ad.card <= N := by rw[← hcardF];exact Finset.card_le_card hAd_sub
   have hp1_direct :
     (if N = 41 then -(9 : ℚ) / 1000 else -(84 : ℚ) / 10000) * (Ad.card : ℚ) +
     (148 : ℚ) / 10000 * ((N - Ad.card : ℕ) : ℚ) <=
      ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
    rw[← Finset.union_sdiff_of_subset hAd_sub,Finset.sum_union Finset.disjoint_sdiff]
    have h1 : (if N = 41 then -(9 : ℚ) / 1000 else -(84 : ℚ) / 10000) * (Ad.card : ℚ) <=
      ∑ d ∈ Ad,cv rot d.fst * q5 rot d := by
     calc
      _ = ∑ _d ∈ Ad,(if N = 41 then -(9 : ℚ) / 1000 else -(84 : ℚ) / 10000) := by
        rw[Finset.sum_const,nsmul_eq_mul];ring
      _ <= _ := Finset.sum_le_sum fun d hd => by
        obtain ⟨hdF,hL⟩ := _mF.mp hd
        split_ifs with h41
        . exact ((hdart_tab d hdF).2.2.1 hL).1 h41
        . exact ((hdart_tab d hdF).2.2.1 hL).2 (by omega)
    have h2 : (148 : ℚ) / 10000 * ((N - Ad.card : ℕ) : ℚ) <=
      ∑ d ∈ q2 rot F \ Ad,cv rot d.fst * q5 rot d := by
     rw[← hnonAd_card]
     calc
      _ = ∑ _d ∈ q2 rot F \ Ad,((148 : ℚ) / 10000) := by
        rw[Finset.sum_const,nsmul_eq_mul];ring
      _ <= _ := Finset.sum_le_sum fun d hd => by
        obtain ⟨hdF,hnotA⟩ := Finset.mem_sdiff.mp hd
        rcases honly3 d hdF with h | h | h
        . exact absurd (_mF.mpr ⟨hdF,h⟩) hnotA
        . exact (hdart_tab d hdF).2.2.2.2.2.2 (Or.inl h)
        . exact (hdart_tab d hdF).2.2.2.2.2.2 (Or.inr h)
    linarith
   by_cases hL12 : L7.card <= 12
   .
    have hp2_sum_nn : 0 <= ∑ v : Fin n,cv rot v * z9 rot v (.face F) :=
     Finset.sum_nonneg (fun v _ => hp2_nn v)
    have hAQ : (Ad.card : ℚ) <= 24 := by exact_mod_cast (show Ad.card <= 24 by omega)
    rw[zv]
    rcases hN4041 with h40 | h41
    .
     rw[if_neg (by omega : N ≠ 41)] at hp1_direct
     have hsubQ : ((N - Ad.card : ℕ) : ℚ) = 40 - (Ad.card : ℚ) := by
      rw[Nat.cast_sub hAd_leN,h40];norm_num
     rw[hsubQ] at hp1_direct;linarith
    .
     rw[if_pos h41] at hp1_direct
     have hsubQ : ((N - Ad.card : ℕ) : ℚ) = 41 - (Ad.card : ℚ) := by
      rw[Nat.cast_sub hAd_leN,h41];norm_num
     rw[hsubQ] at hp1_direct;linarith
   have hrmk : ∀ e ∈ L7,
     _fz rot (rot (_fs rot e)) = 3 /\
     q0 rot ((_fs rot)^[2] e).fst = [3,3,3,N] /\
     _fz rot (rot ((_fs rot)^[2] e)) = 3 := by
    intro e heL
    obtain ⟨heF,he7⟩ := _mF.mp heL
    have heN : _fz rot e = N := by rw[← qa,(q3 rot F e).mp heF]
    set e₁ := _fs rot e
    have he1F : e₁ ∈ q2 rot F := q9 rot F heF
    have he1N : _fz rot e₁ = N := by rw[qo,heN]
    have he1_in7 : _fz rot (rot.symm e₁) = 7 := by rw[q8,he7]
    have hLe1 : q0 rot e₁.fst = [3,7,N] := by
     have : e₁ ∈ Ad := by rw[hAd_eq];exact _mF.mpr ⟨he1F,Or.inr he1_in7⟩
     exact (_mF.mp this).2
    have he1_out3 : _fz rot (rot e₁) = 3 := by
     have hr := qe rot q7 q1 hLe1
     rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
    have he1E3 : e₁ ∈ E3 := _mF.mpr ⟨he1F,he1_out3⟩
    set e₂ := _fs rot e₁
    have he2F : e₂ ∈ q2 rot F := q9 rot F he1F
    have he2N : _fz rot e₂ = N := by rw[qo,he1N]
    have hLe2 : q0 rot e₂.fst = [3,3,3,N] := by
     rcases honly3 e₂ he2F with h | h | h
     .
      exfalso;have : e₁ ∈ E3_spec := _mF.mpr ⟨he1E3,Or.inl ⟨hLe1,Or.inl h⟩⟩
      rw[hE3_spec_empty] at this;simp at this
     .
      exfalso;have : e₁ ∈ E3_spec := _mF.mpr ⟨he1E3,Or.inl ⟨hLe1,Or.inr h⟩⟩
      rw[hE3_spec_empty] at this;simp at this
     . exact h
    have he2_out3 : _fz rot (rot e₂) = 3 := by
     have hmem : _fz rot (rot e₂) ∈ q0 rot e₂.fst := zz rot q1 e₂
     rw[hLe2] at hmem;simp only[_lC,_lN,or_false] at hmem
     rcases hmem with h | h | h | h
     . exact h
     . exact h
     . exact h
     .
      exfalso
      have hcntN : (q0 rot e₂.fst).count N = 1 := by
       rw[hLe2];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
      exact zj rot q7 q1 e₂
       (qF rot hcntN (qx rot q1 e₂) rfl h he2N)
    exact ⟨he1_out3,hLe2,he2_out3⟩
   set f := _fs rot
   set S1 := L7.image f
   set S2 := L7.image (fun e => f (f e))
   have hS1_sub : S1 ⊆ q2 rot F := fun x hx => by
    obtain ⟨e,he,rfl⟩ := _mI.mp hx
    exact q9 rot F (_mF.mp he).1
   have hS2_sub : S2 ⊆ q2 rot F := fun x hx => by
    obtain ⟨e,he,rfl⟩ := _mI.mp hx
    exact q9 rot F (q9 rot F (_mF.mp he).1)
   have h01 : Disjoint L7 S1 := by
    rw[Finset.disjoint_left];intro x hx0 hx1
    obtain ⟨e,he,rfl⟩ := _mI.mp hx1
    have h7 := (_mF.mp hx0).2
    have h3 := (hrmk e he).1;omega
   have h02 : Disjoint L7 S2 := by
    rw[Finset.disjoint_left];intro x hx0 hx2
    obtain ⟨e,he,rfl⟩ := _mI.mp hx2
    have h7 := (_mF.mp hx0).2
    have h3 : _fz rot (rot (f (f e))) = 3 := (hrmk e he).2.2
    omega
   have h12 : Disjoint S1 S2 := by
    rw[Finset.disjoint_left];intro x hx1 hx2
    obtain ⟨e,he,rfl⟩ := _mI.mp hx2
    obtain ⟨e',he',heq⟩ := _mI.mp hx1
    have heq' : e' = f e := f.injective heq
    have h7 : _fz rot (rot (f e)) = 7 := by rw[← heq'];exact (_mF.mp he').2
    have h3 := (hrmk e he).1;omega
   set S39 := L7 ∪ (S1 ∪ S2)
   have hS39_sub : S39 ⊆ q2 rot F :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.union_subset hS1_sub hS2_sub)
   have hS39_card : S39.card = 3 * L7.card := by
    have hinj2 : Function.Injective (fun e => f (f e)) := f.injective.comp f.injective
    rw[Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h01,h02⟩),
     Finset.card_union_of_disjoint h12,
     Finset.card_image_of_injective L7 f.injective,
     Finset.card_image_of_injective L7 hinj2]
    omega
   have hL13 : L7.card = 13 := by
    have hle := Finset.card_le_card hS39_sub;rw[hS39_card,hcardF] at hle;omega
   have hAd26 : Ad.card = 26 := by omega
   have hp1_ge_m12 : -(12 : ℚ) / 1000 <= ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
    rcases hN4041 with h40 | h41
    . rw[if_neg (by omega : N ≠ 41),hAd26,h40] at hp1_direct;norm_num at hp1_direct;linarith
    . rw[if_pos h41,hAd26,h41] at hp1_direct;norm_num at hp1_direct;linarith
   have hex_gap : ∃ e₀ ∈ L7,f^[3] e₀ ∉ S39 := by
    by_contra hno;push Not at hno
    have hclosed : ∀ x ∈ S39,f x ∈ S39 := by
     intro x hx
     rcases _mV.mp hx with hx0 | hx12
     . exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hx0))
     .
      rcases _mV.mp hx12 with hx1 | hx2
      .
       obtain ⟨e,he,rfl⟩ := _mI.mp hx1
       exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e => f (f e)) he))
      .
       obtain ⟨e,he,rfl⟩ := _mI.mp hx2
       exact hno e he
    obtain ⟨e₀,he₀⟩ := Finset.card_pos.mp (by omega : 0 < L7.card)
    have he₀F : e₀ ∈ q2 rot F := (_mF.mp he₀).1
    have he₀N : _fz rot e₀ = N := by rw[← qa,(q3 rot F e₀).mp he₀F]
    have hall : ∀ k,f^[k] e₀ ∈ S39 := fun k => by
     induction k with
     | zero => exact Finset.mem_union_left _ he₀
     | succ k ih => simpa[Function.iterate_succ_apply'] using hclosed _ ih
    have hsub : (Finset.range N).image (fun k => f^[k] e₀) ⊆ S39 := fun x hx => by
     obtain ⟨k,_,rfl⟩ := _mI.mp hx;exact hall k
    have hinj : Set.InjOn (fun k => f^[k] e₀) (Finset.range N) := fun i hi j hj hij =>
     qB rot e₀ (by rw[he₀N];exact _mR.mp hi)
      (by rw[he₀N];exact _mR.mp hj) hij
    have hc := Finset.card_le_card hsub
    rw[Finset.card_image_of_injOn hinj,Finset.card_range,hS39_card,hL13] at hc;omega
   obtain ⟨e₀,he0L,he3_notS⟩ := hex_gap
   obtain ⟨he0F,he0_7⟩ := _mF.mp he0L
   have he0N : _fz rot e₀ = N := by rw[← qa,(q3 rot F e₀).mp he0F]
   set e₁ := f e₀;set e₂ := f e₁;set e₃ := f e₂;set e₄ := f e₃;set e₅ := f e₄
   have he1F : e₁ ∈ q2 rot F := q9 rot F he0F
   have he2F : e₂ ∈ q2 rot F := q9 rot F he1F
   have he3F : e₃ ∈ q2 rot F := q9 rot F he2F
   have he4F : e₄ ∈ q2 rot F := q9 rot F he3F
   have he5F : e₅ ∈ q2 rot F := q9 rot F he4F
   have he1_3 : _fz rot (rot e₁) = 3 := (hrmk e₀ he0L).1
   have hLe2 : q0 rot e₂.fst = [3,3,3,N] := (hrmk e₀ he0L).2.1
   have he2_3 : _fz rot (rot e₂) = 3 := (hrmk e₀ he0L).2.2
   have hLe1 : q0 rot e₁.fst = [3,7,N] := by
    have : e₁ ∈ Ad := by
     rw[hAd_eq];exact _mF.mpr ⟨he1F,Or.inr (by rw[q8,he0_7])⟩
    exact (_mF.mp this).2
   have hnext_in_L7 : ∀ {x : G.Dart},x ∉ S39 -> f x ∈ S39 -> f x ∈ L7 := by
    intro x hxnot hfx
    rcases _mV.mp hfx with h0 | h12
    . exact h0
    .
     rcases _mV.mp h12 with h1 | h2
     .
      obtain ⟨e,he,heq⟩ := _mI.mp h1
      have : x = e := f.injective heq.symm
      exact absurd (this ▸ Finset.mem_union_left _ he) hxnot
     .
      obtain ⟨e,he,heq⟩ := _mI.mp h2
      have : x = f e := f.injective heq.symm
      exact absurd (this ▸ Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f he))) hxnot
   have hLe3 : q0 rot e₃.fst = [3,3,3,N] := by
    have he3_in3 : _fz rot (rot.symm e₃) = 3 := by rw[q8,he2_3]
    have hcomp_card : (q2 rot F \ S39).card <= 2 := by
     have := Finset.card_sdiff_add_card_eq_card hS39_sub;rw[hcardF,hS39_card,hL13] at this;omega
    by_cases he4S : e₄ ∈ S39
    .
     have he4L : e₄ ∈ L7 := hnext_in_L7 he3_notS he4S
     have he4_7 : _fz rot (rot e₄) = 7 := (_mF.mp he4L).2
     have he4N : _fz rot e₄ = N := by rw[← qa,(q3 rot F e₄).mp he4F]
     have hLe4 : q0 rot e₄.fst = [3,7,N] := by
      have : e₄ ∈ Ad := by rw[hAd_eq];exact _mF.mpr ⟨he4F,Or.inl he4_7⟩
      exact (_mF.mp this).2
     have he4_in3 : _fz rot (rot.symm e₄) = 3 := by
      have hr := qe rot q7 q1 hLe4
      rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
     have he3_out3 : _fz rot (rot e₃) = 3 := by rw[← q8];exact he4_in3
     have he3E3 : e₃ ∈ E3 := _mF.mpr ⟨he3F,he3_out3⟩
     rcases honly3 e₃ he3F with h | h | h
     .
      exfalso;have : e₃ ∈ E3_spec := _mF.mpr ⟨he3E3,Or.inl ⟨h,Or.inl hLe4⟩⟩
      rw[hE3_spec_empty] at this;simp at this
     .
      exfalso;have : e₃ ∈ E3_spec := _mF.mpr ⟨he3E3,Or.inr ⟨h,hLe4⟩⟩
      rw[hE3_spec_empty] at this;simp at this
     . exact h
    ·
     have he5S : e₅ ∈ S39 := by
      by_contra he5_not
      have hsub3 : ({e₃,e₄,e₅} : Finset G.Dart) ⊆ q2 rot F \ S39 := by
       intro x hx;simp only[_mN,_mS] at hx
       rcases hx with rfl | rfl | rfl
       . exact Finset.mem_sdiff.mpr ⟨he3F,he3_notS⟩
       . exact Finset.mem_sdiff.mpr ⟨he4F,he4S⟩
       . exact Finset.mem_sdiff.mpr ⟨he5F,he5_not⟩
      have h34 : e₃ ≠ e₄ := fun h => by
       have := qB rot e₀ (i := 3) (j := 4) (by omega) (by omega) h;omega
      have h35 : e₃ ≠ e₅ := fun h => by
       have := qB rot e₀ (i := 3) (j := 5) (by omega) (by omega) h;omega
      have h45 : e₄ ≠ e₅ := fun h => by
       have := qB rot e₀ (i := 4) (j := 5) (by omega) (by omega) h;omega
      have h3c : ({e₃,e₄,e₅} : Finset G.Dart).card = 3 := by
       rw[Finset.card_insert_of_notMem (by simp [h34,h35]),Finset.card_pair h45]
      have := Finset.card_le_card hsub3;omega
     have he5L : e₅ ∈ L7 := hnext_in_L7 he4S he5S
     have he5_7 : _fz rot (rot e₅) = 7 := (_mF.mp he5L).2
     have he5N : _fz rot e₅ = N := by rw[← qa,(q3 rot F e₅).mp he5F]
     have hLe5 : q0 rot e₅.fst = [3,7,N] := by
      have : e₅ ∈ Ad := by rw[hAd_eq];exact _mF.mpr ⟨he5F,Or.inl he5_7⟩
      exact (_mF.mp this).2
     have he5_in3 : _fz rot (rot.symm e₅) = 3 := by
      have hr := qe rot q7 q1 hLe5
      rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
     have he4_out3 : _fz rot (rot e₄) = 3 := by rw[← q8];exact he5_in3
     have he4E3 : e₄ ∈ E3 := _mF.mpr ⟨he4F,he4_out3⟩
     have hLe4 : q0 rot e₄.fst = [3,3,3,N] := by
      rcases honly3 e₄ he4F with h | h | h
      .
       exfalso;have : e₄ ∈ E3_spec := _mF.mpr ⟨he4E3,Or.inl ⟨h,Or.inl hLe5⟩⟩
       rw[hE3_spec_empty] at this;simp at this
      .
       exfalso;have : e₄ ∈ E3_spec := _mF.mpr ⟨he4E3,Or.inr ⟨h,hLe5⟩⟩
       rw[hE3_spec_empty] at this;simp at this
      . exact h
     have he4N : _fz rot e₄ = N := by rw[← qa,(q3 rot F e₄).mp he4F]
     have he4_in3 : _fz rot (rot.symm e₄) = 3 := by
      have hmem : _fz rot (rot.symm e₄) ∈ q0 rot e₄.fst := z3 rot q1 e₄
      rw[hLe4] at hmem;simp only[_lC,_lN,or_false] at hmem
      rcases hmem with h | h | h | h
      . exact h
      . exact h
      . exact h
      .
       exfalso
       have hcntN : (q0 rot e₄.fst).count N = 1 := by
        rw[hLe4];simp only[List.count_cons,List.count_nil,_bE];split_ifs <;> omega
       exact z2 rot q7 q1 e₄
        (qF rot hcntN (qg rot q1 e₄) rfl h he4N)
     have he3_out3 : _fz rot (rot e₃) = 3 := by rw[← q8];exact he4_in3
     have hcnt3 : 2 <= (q0 rot e₃.fst).count 3 :=
      qt rot q7 q1 e₃ he3_out3 he3_in3
     rcases honly3 e₃ he3F with h | h | h
     . rw[h] at hcnt3;simp only[List.count_cons,List.count_nil,_bE] at hcnt3;split_ifs at hcnt3 <;> omega
     . rw[h] at hcnt3;simp only[List.count_cons,List.count_nil,_bE] at hcnt3;split_ifs at hcnt3 <;> omega
     . exact h
   obtain ⟨w₂,hw2_sp⟩ := jn rot q7 q1 qA qv qc hN4041
    he0F he0_7 he1_3 he2_3 hLe1 hLe2 hLe3
   have hw2_ge23 := (zU rot q7 q1 qA qv qc w₂ hF14).2 hw2_sp
   have hp2_ge23 : (23 : ℚ) / 1000 <= ∑ v : Fin n,cv rot v * z9 rot v (.face F) :=
    hw2_ge23.trans (Finset.single_le_sum (fun v _ => hp2_nn v) (_mU w₂))
   rw[zv];linarith
  exact ⟨by linarith,fun _ => hge11⟩
 ·
  have hE3_empty : E3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE3
  have hcf_p2 : qO rot (.face F) = ∑ v : Fin n,cv rot v * z9 rot v (.face F) := by
   rw[zv,hsum_p1,hE3_empty,Finset.sum_empty,zero_add]
  have hnn : 0 <= qO rot (.face F) := by rw[hcf_p2];exact Finset.sum_nonneg (fun v _ => hp2_nn v)
  refine ⟨hnn,fun ⟨v,hv⟩ => ?_⟩
  have hp1_0 : zQ rot v (.face F) = 0 := by
   unfold zQ
   refine Finset.sum_eq_zero fun d hd => ?_
   have hdF : d ∈ q2 rot F := (q3 rot F d).mpr (_mF.mp hd).2
   have hdN : _fz rot d = N := by rw[← qa,(q3 rot F d).mp hdF]
   by_cases h3 : 3 ∈ q0 rot d.fst
   .
    exfalso
    rcases wz rot q7 q1 qc hF14 hdN h3 with h1 | h2
    . have : d ∈ E3 := _mF.mpr ⟨hdF,h1⟩;rw[hE3_empty] at this;simp at this
    .
     have : (_fs rot).symm d ∈ E3 := _mF.mpr
      ⟨qn rot F hdF,by rw[qw,h2]⟩
     rw[hE3_empty] at this;simp at this
   .
    rcases (hdart_tab d hdF).1 with h | h | h | h | h | h | h
    . exact (hdart_tab d hdF).2.1 h
    all_goals (exfalso;apply h3;rw[h];simp)
  have hp2_ne : z9 rot v (.face F) ≠ 0 := by intro h;apply hv;unfold z5;rw[hp1_0,h,add_zero]
  have hmem_sp : F ∈ qj rot v := by
   rw[wm rot q7 q1 qA qv (qc v) F] at hp2_ne
   by_contra hnot;rw[if_neg hnot] at hp2_ne;exact hp2_ne rfl
  have hge23 := (zU rot q7 q1 qA qv qc v hF14).2 hmem_sp
  have hle := Finset.single_le_sum (fun w _ => hp2_nn w) (_mU v)
  rw[← hcf_p2] at hle;linarith
lemma wd (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  (v : Fin n) {F : qR rot} (hF11 : q4 rot F = 11) :
  0 <= cv rot v * z9 rot v (.face F) /\
  (F ∈ qj rot v -> (23 : ℚ) / 1000 <= cv rot v * z9 rot v (.face F)) /\
  (F ∈ qj rot v ->
   (q0 rot v = [3,3,3,5] \/ q0 rot v = [3,3,3,7] \/ q0 rot v = [3,3,4,7]) ->
   (37 : ℚ) / 1000 <= cv rot v * z9 rot v (.face F)) := by
 rw[wm rot q7 q1 qA qv (qc v) F]
 by_cases hmem : F ∈ qj rot v
 .
  rw[if_pos hmem]
  have hcan : zN (q0 rot v) (qf rot v) = true := by
   unfold qj at hmem
   dsimp only at hmem
   split_ifs at hmem with hTS
   . simp [zN,hTS]
   .
    cases hL : q0 rot v with
    | nil => simp [hL] at hmem
    | cons a L1 =>
     cases L1 with
     | nil => simp [hL] at hmem
     | cons b L2 =>
      cases L2 with
      | nil => simp [hL] at hmem
      | cons c L3 =>
       cases L3 with
       | nil =>
        rw[hL] at hmem;dsimp only at hmem
        unfold zo at hmem
        split_ifs at hmem with h1 h2 h3 h4 h5 h6
        . rcases h1 with ⟨rfl,rfl,rfl | rfl⟩ <;> simp [zN]
        . rcases h2 with ⟨rfl,rfl,rfl⟩;simp [zN]
        . rcases h3 with ⟨rfl,rfl,hc5,hc41⟩;simp [zN,hc5,hc41]
        . exfalso;have := (_mF.mp hmem).2;omega
        . exfalso;have := (_mF.mp hmem).2;omega
        . rcases h6 with ⟨rfl,rfl,rfl⟩;simp [zN]
        . simp at hmem
       | cons d L4 =>
        cases L4 with
        | nil =>
         rw[hL] at hmem;dsimp only at hmem
         unfold zl at hmem
         split_ifs at hmem with h1 h2 h3 h4 h5 h6 h7
         . rcases h1 with ⟨rfl,rfl,rfl,rfl⟩;simp [zN]
         . rcases h2 with ⟨rfl,rfl,rfl,rfl | rfl⟩ <;> simp [zN]
         . rcases h3 with ⟨rfl,rfl,rfl,hd6,hd10⟩;simp [zN];omega
         . rcases h4 with ⟨rfl,rfl,rfl,rfl⟩;simp [zN]
         . rcases h5 with ⟨rfl,rfl,rfl,rfl | rfl⟩ <;> simp [zN]
         . rcases h6 with ⟨rfl,rfl,rfl,rfl⟩;simp [zN,h7]
         . simp at hmem
         . simp at hmem
        | cons e L5 =>
         cases L5 with
         | nil =>
          rw[hL] at hmem;dsimp only at hmem
          unfold w0 at hmem
          split_ifs at hmem with h1
          . rcases h1 with ⟨rfl,rfl,rfl,rfl,rfl⟩;simp [zN]
          . simp at hmem
         | cons _ _ => rw[hL] at hmem;simp at hmem
  have hsp := qE jO (qc v)
  simp only[List.all_cons,List.all_nil,Bool.and_true,_bA] at hsp
  have hsps : (if zN (q0 rot v) (qf rot v) then
     qp (q0 rot v) (qY (q0 rot v) (qf rot v) : ℤ) 84 23 1000 else true) = true /\
    (if q0 rot v == [3,3,3,5] || q0 rot v == [3,3,3,7] || q0 rot v == [3,3,4,7] then
     qp (q0 rot v) (qY (q0 rot v) (qf rot v) : ℤ) 84 37 1000 else true) = true := by
   cases qf rot v <;> [exact hsp.1;exact hsp.2]
  have hb23 := hsps.1;simp only[hcan,↓reduceIte] at hb23
  have h23 := ql rot v (qc v) (by omega) (by omega) hb23
  have hmul_eq : cv rot v * qW (q0 rot v) (qf rot v) =
    (((qY (q0 rot v) (qf rot v) : ℤ) : ℚ) / (84 : ℤ)) * cv rot v := by
   unfold qW;push_cast;ring
  have hge23 : (23 : ℚ) / 1000 <= cv rot v * qW (q0 rot v) (qf rot v) := by
   rw[hmul_eq];norm_num at h23 ⊢;exact h23
  refine ⟨by linarith,fun _ => hge23,fun _ hstr => ?_⟩
  have hcond : (q0 rot v == [3,3,3,5] || q0 rot v == [3,3,3,7] || q0 rot v == [3,3,4,7]) = true := by
   rcases hstr with h | h | h <;> simp [h]
  have hb37 := hsps.2;simp only[hcond,↓reduceIte] at hb37
  have h37 := ql rot v (qc v) (by omega) (by omega) hb37
  rw[hmul_eq];norm_num at h37 ⊢;exact h37
 .
  rw[if_neg hmem,mul_zero]
  exact ⟨le_refl 0,fun h => absurd h hmem,fun h _ => absurd h hmem⟩
lemma zf (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {d : G.Dart} (hdF : d ∈ q2 rot F)
  (hL : q0 rot d.fst = [3,11,13]) (hbeta : qk rot d.fst = true) :
  (_fz rot (rot d) = 3 /\
   q0 rot (_fs rot d).fst = [3,11,11] /\
   _fz rot (rot (_fs rot d)) = 11) \/
  (_fz rot (rot.symm d) = 3 /\
   q0 rot ((_fs rot).symm d).fst = [3,11,11] /\
   _fz rot (rot ((_fs rot).symm d)) = 3) := by
 have hd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
 have hhas : w8 rot d.fst := (of_decide_eq_true hbeta).2.1
 obtain ⟨t,ht_mem,ht3,ht11⟩ := hhas
 have hcnt3 : (q0 rot d.fst).count 3 = 1 := by rw[hL];decide
 have hrot3 := qe rot q7 q1 hL
 rcases hrot3 with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
 . omega
 ·
  left
  have ht_eq : t = rot d := qF rot hcnt3
   ((q6 _ _).mp ht_mem) (qx rot q1 d) ht3 h1
  rw[ht_eq] at ht11
  set e := _fs rot d
  have he11 : _fz rot e = 11 := by rw[qo,hd11]
  have he_in3 : _fz rot (rot.symm e) = 3 := by rw[q8,h1]
  have hx_fst : (_fs rot (rot d)).symm.fst = e.fst := by
   have hff : _fs rot (_fs rot (rot d)) = d.symm := by
    have hcyc := qq rot d.symm
    have hsz : _fz rot d.symm = 3 := by rw[← qh,h1]
    have hfs : _fs rot d.symm = rot d := by
     change rot d.symm.symm = rot d;rw[SimpleGraph.Dart.symm_symm]
    rw[hsz,Function.iterate_succ_apply,hfs,Function.iterate_succ_apply'] at hcyc
    simpa using hcyc
   have h1' := qS rot q1 (_fs rot (rot d))
   rw[hff] at h1'
   change (_fs rot (rot d)).snd = (_fs rot d).fst
   rw[qS rot q1 d];exact h1'.symm
  set x := (_fs rot (rot d)).symm
  have hx11 : _fz rot x = 11 := ht11
  have hrot_x : rot x = rot.symm e := by
   have hff : _fs rot (_fs rot (rot d)) = d.symm := by
    have hcyc := qq rot d.symm
    have hsz : _fz rot d.symm = 3 := by rw[← qh,h1]
    have hfs : _fs rot d.symm = rot d := by
     change rot d.symm.symm = rot d;rw[SimpleGraph.Dart.symm_symm]
    rw[hsz,Function.iterate_succ_apply,hfs,Function.iterate_succ_apply'] at hcyc
    simpa using hcyc
   rw[qz];exact hff
  have hx_ne_e : x ≠ e := by
   intro heq
   have h2' : rot (rot x) = e := by rw[hrot_x,qs]
   rw[heq] at h2'
   exact zL rot q7 q1 e h2'
  have hcnt11 : 2 <= (q0 rot e.fst).count 11 := by
   rw[ws]
   have hsub : ({e,x} : Finset G.Dart) ⊆ (qd G e.fst).filter (fun z => _fz rot z = 11) := by
    intro z hz;simp only[_mN,_mS] at hz
    rcases hz with rfl | rfl
    . exact _mF.mpr ⟨(q6 _ _).mpr rfl,he11⟩
    . exact _mF.mpr ⟨(q6 _ _).mpr hx_fst,hx11⟩
   linarith [Finset.card_le_card hsub,Finset.card_pair hx_ne_e.symm]
  have hcnt3' : 1 <= (q0 rot e.fst).count 3 := by
   rw[ws]
   have : rot.symm e ∈ (qd G e.fst).filter (fun z => _fz rot z = 3) :=
    _mF.mpr ⟨(q6 _ _).mpr (qg rot q1 e),he_in3⟩
   exact Finset.card_pos.mpr ⟨_,this⟩
  have hadm_e := qE w4 (qc e.fst)
  have hLe : q0 rot e.fst = [3,11,11] := by
   simp only[_bA,_bO,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not,_bE] at hadm_e
   rcases hadm_e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 with h | h
   . exfalso;rcases h with h | h <;> omega
   . exact h
  have he_out11 : _fz rot (rot e) = 11 := by
   have hr := qe rot q7 q1 hLe
   rcases hr with ⟨h,_⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ <;> omega
  exact ⟨h1,hLe,he_out11⟩
 ·
  right
  have ht_eq : t = rot.symm d := qF rot hcnt3
   ((q6 _ _).mp ht_mem) (qg rot q1 d) ht3 h2
  rw[ht_eq] at ht11
  set e := (_fs rot).symm d
  have he11 : _fz rot e = 11 := by
   have := qo rot e;rw[qs] at this;rw[← this,hd11]
  have he_out3 : _fz rot (rot e) = 3 := by rw[qw,h2]
  have hft : _fs rot (rot.symm d) = rot e := by
   rw[← zh rot d]
   change rot e.symm.symm = rot e;rw[SimpleGraph.Dart.symm_symm]
  have hrre11 : _fz rot (rot (rot e)) = 11 := by
   rw[qh,← hft];exact ht11
  have hne : rot (rot e) ≠ e := zL rot q7 q1 e
  have hcnt11 : 2 <= (q0 rot e.fst).count 11 := by
   rw[ws]
   have hsub : ({e,rot (rot e)} : Finset G.Dart) ⊆
     (qd G e.fst).filter (fun z => _fz rot z = 11) := by
    intro z hz;simp only[_mN,_mS] at hz
    rcases hz with rfl | rfl
    . exact _mF.mpr ⟨(q6 _ _).mpr rfl,he11⟩
    . exact _mF.mpr ⟨(q6 _ _).mpr (by rw[qx rot q1,qx rot q1]),hrre11⟩
   linarith [Finset.card_le_card hsub,Finset.card_pair hne.symm]
  have hcnt3' : 1 <= (q0 rot e.fst).count 3 := by
   rw[ws]
   have : rot e ∈ (qd G e.fst).filter (fun z => _fz rot z = 3) :=
    _mF.mpr ⟨(q6 _ _).mpr (qx rot q1 e),he_out3⟩
   exact Finset.card_pos.mpr ⟨_,this⟩
  have hadm_e := qE w4 (qc e.fst)
  have hLe : q0 rot e.fst = [3,11,11] := by
   simp only[_bA,_bO,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not,_bE] at hadm_e
   rcases hadm_e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 with h | h
   . exfalso;rcases h with h | h <;> omega
   . exact h
  exact ⟨h2,hLe,he_out3⟩
 . omega
lemma jI (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11) :
  let Bd := (q2 rot F).filter (fun d => q0 rot d.fst = [3,11,13] /\ qk rot d.fst = true)
  let Cd := (q2 rot F).filter (fun d => q0 rot d.fst = [3,11,11])
  (∀ d ∈ q2 rot F \ (Bd ∪ Cd),0 <= cv rot d.fst * q5 rot d + (2 : ℚ) / 1000) /\
  -(22 : ℚ) / 1000 + ∑ d ∈ q2 rot F \ (Bd ∪ Cd),
    (cv rot d.fst * q5 rot d + (2 : ℚ) / 1000) <=
   ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
 intro Bd Cd
 have hcardF : (q2 rot F).card = 11 := by rw[zH,hF11]
 have hdart_lb : ∀ d ∈ q2 rot F,
   (d ∈ Bd -> -(361 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) /\
   (d ∈ Cd -> (279 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) /\
   (d ∉ Bd -> -(200 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) := by
  intro d hdF
  have hd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
  have h11m : 11 ∈ q0 rot d.fst := (qu rot d.fst 11).mpr ⟨d,rfl,hd11⟩
  have ht := qE jp (qc d.fst)
  simp only[decide_eq_true h11m,Bool.not_true,Bool.false_eq_true,↓reduceIte,
   List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 11
    if qZ (q0 rot d.fst) then qp (q0 rot d.fst) w 84 27 1000
    else if z0 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 15 1000
    else if z4 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 14 1000
    else if q0 rot d.fst == [3,11,11] then qp (q0 rot d.fst) w 84 279 100000
    else if q0 rot d.fst == [3,11,13] then
     if qk rot d.fst then qp (q0 rot d.fst) w 84 (-361) 100000
     else qp (q0 rot d.fst) w 84 (-121) 100000
    else if j5 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-200) 100000
    else false) = true := by
   cases qk rot d.fst <;> cases qf rot d.fst <;>
    [exact ht.1.1;exact ht.1.2;exact ht.2.1;exact ht.2.2]
  have hw_eq : cv rot d.fst * q5 rot d =
    (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 11 : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot d.fst := by
   unfold q5 zk;rw[hd11];push_cast;ring
  refine ⟨?_,?_,?_⟩
  .
   intro hdB
   obtain ⟨_,hL,hb⟩ := _mF.mp hdB
   have h1 : qZ (q0 rot d.fst) = false := by rw[hL];rfl
   have h2 : z0 (q0 rot d.fst) = false := by rw[hL];rfl
   have h3 : z4 (q0 rot d.fst) = false := by rw[hL];rfl
   have h4 : (q0 rot d.fst == [3,11,11]) = false := by rw[hL];rfl
   have h5 : (q0 rot d.fst == [3,11,13]) = true := by rw[hL];rfl
   simp only[h1,h2,h3,h4,h5,hb,Bool.false_eq_true,↓reduceIte] at hts
   have h1' := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq,hb];norm_num at h1' ⊢;exact h1'
  .
   intro hdC
   have hL := (_mF.mp hdC).2
   have h1 : qZ (q0 rot d.fst) = false := by rw[hL];rfl
   have h2 : z0 (q0 rot d.fst) = false := by rw[hL];rfl
   have h3 : z4 (q0 rot d.fst) = false := by rw[hL];rfl
   have h4 : (q0 rot d.fst == [3,11,11]) = true := by rw[hL];rfl
   simp only[h1,h2,h3,h4,Bool.false_eq_true,↓reduceIte] at hts
   have h1' := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at h1' ⊢;exact h1'
  .
   intro hdnotB
   split_ifs at hts with h1 h2 h3 h4 h5 h6 h7
   .
    have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at hg ⊢;linarith
   .
    have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at hg ⊢;linarith
   .
    have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at hg ⊢;linarith
   .
    have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at hg ⊢;linarith
   . exfalso;exact hdnotB (_mF.mpr ⟨hdF,_bE.mp h5,h6⟩)
   .
    have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at hg ⊢;linarith
   .
    have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
    rw[hw_eq];norm_num at hg ⊢;linarith
 let φ : G.Dart -> G.Dart := fun d =>
  if _fz rot (rot d) = 3 then _fs rot d else (_fs rot).symm d
 have hφ_maps : ∀ d ∈ Bd,φ d ∈ Cd := by
  intro d hdB
  obtain ⟨hdF,hL,hbeta⟩ := _mF.mp hdB
  rcases zf rot q7 q1 qc hF11 hdF hL hbeta with ⟨h3,hLC,_⟩ | ⟨h3,hLC,_⟩
  .
   dsimp only[φ];rw[if_pos h3]
   exact _mF.mpr ⟨q9 rot F hdF,hLC⟩
  .
   have hne3 : _fz rot (rot d) ≠ 3 := by
    have hd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
    have hr := qe rot q7 q1 hL
    rcases hr with ⟨h,_⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ | ⟨h,_⟩ <;> omega
   dsimp only[φ];rw[if_neg hne3]
   exact _mF.mpr ⟨qn rot F hdF,hLC⟩
 have hφ_inj : Set.InjOn φ (Bd : Set G.Dart) := by
  intro d₁ hd1 d₂ hd2 heq
  obtain ⟨hd1F,hL1,hb1⟩ := _mF.mp hd1
  obtain ⟨hd2F,hL2,hb2⟩ := _mF.mp hd2
  have h1 := zf rot q7 q1 qc hF11 hd1F hL1 hb1
  have h2 := zf rot q7 q1 qc hF11 hd2F hL2 hb2
  have hd1_11 : _fz rot d₁ = 11 := by rw[← qa,(q3 rot F d₁).mp hd1F,hF11]
  have hd2_11 : _fz rot d₂ = 11 := by rw[← qa,(q3 rot F d₂).mp hd2F,hF11]
  rcases h1 with ⟨h1_3,_,h1_out⟩ | ⟨h1_3,_,h1_out⟩ <;>
  rcases h2 with ⟨h2_3,_,h2_out⟩ | ⟨h2_3,_,h2_out⟩
  .
   dsimp only[φ] at heq;rw[if_pos h1_3,if_pos h2_3] at heq
   exact (_fs rot).injective heq
  .
   have h2_ne3 : _fz rot (rot d₂) ≠ 3 := by
    have hr := qe rot q7 q1 hL2
    rcases hr with ⟨h,_⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ | ⟨h,_⟩ <;> omega
   dsimp only[φ] at heq;rw[if_pos h1_3,if_neg h2_ne3] at heq
   have := congrArg (fun z => _fz rot (rot z)) heq;omega
  .
   have h1_ne3 : _fz rot (rot d₁) ≠ 3 := by
    have hr := qe rot q7 q1 hL1
    rcases hr with ⟨h,_⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ | ⟨h,_⟩ <;> omega
   dsimp only[φ] at heq;rw[if_neg h1_ne3,if_pos h2_3] at heq
   have := congrArg (fun z => _fz rot (rot z)) heq;omega
  .
   have h1_ne3 : _fz rot (rot d₁) ≠ 3 := by
    have hr := qe rot q7 q1 hL1
    rcases hr with ⟨h,_⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ | ⟨h,_⟩ <;> omega
   have h2_ne3 : _fz rot (rot d₂) ≠ 3 := by
    have hr := qe rot q7 q1 hL2
    rcases hr with ⟨h,_⟩ | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ | ⟨h,_⟩ <;> omega
   dsimp only[φ] at heq;rw[if_neg h1_ne3,if_neg h2_ne3] at heq
   exact (_fs rot).symm.injective heq
 have hB_le_C : Bd.card <= Cd.card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
 have hBC_disj : Disjoint Bd Cd := by
  rw[Finset.disjoint_left];intro d h1 h2
  have hL1 := (_mF.mp h1).2.1
  have hL2 := (_mF.mp h2).2
  rw[hL1] at hL2;simp at hL2
 have hBC_sub : Bd ∪ Cd ⊆ q2 rot F :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
 refine ⟨fun d hd => ?_,?_⟩
 .
  obtain ⟨hdF,hdnot⟩ := Finset.mem_sdiff.mp hd
  have hnotB : d ∉ Bd := fun h => hdnot (Finset.mem_union_left _ h)
  linarith [(hdart_lb d hdF).2.2 hnotB]
 ·
  have hshift : (∑ d ∈ q2 rot F,(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000)) =
    (∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d) + (22 : ℚ) / 1000 := by
   rw[Finset.sum_add_distrib,Finset.sum_const,hcardF,nsmul_eq_mul];ring
  have hsplit : ∑ d ∈ q2 rot F,(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000) =
    (∑ d ∈ Bd,(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000)) +
    (∑ d ∈ Cd,(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000)) +
    (∑ d ∈ q2 rot F \ (Bd ∪ Cd),(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000)) := by
   rw[← Finset.sum_union hBC_disj,← Finset.sum_union Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hBC_sub]
  have hsumB : -(161 : ℚ) / 100000 * (Bd.card : ℚ) <=
    ∑ d ∈ Bd,(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000) := by
   calc
    _ = ∑ _d ∈ Bd,(-(161 : ℚ) / 100000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
    _ <= _ := Finset.sum_le_sum fun d hd => by
      have := (hdart_lb d (_mF.mp hd).1).1 hd;linarith
  have hsumC : (479 : ℚ) / 100000 * (Cd.card : ℚ) <=
    ∑ d ∈ Cd,(cv rot d.fst * q5 rot d + (2 : ℚ) / 1000) := by
   calc
    _ = ∑ _d ∈ Cd,((479 : ℚ) / 100000) := by rw[Finset.sum_const,nsmul_eq_mul];ring
    _ <= _ := Finset.sum_le_sum fun d hd => by
      have := (hdart_lb d (_mF.mp hd).1).2.1 hd;linarith
  have hBC_Q : (Bd.card : ℚ) <= (Cd.card : ℚ) := by exact_mod_cast hB_le_C
  have hB_nn : (0 : ℚ) <= (Bd.card : ℚ) := by positivity
  linarith
lemma y1 (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11) :
  ((∃ v : Fin n,F ∈ qj rot v) -> (1 : ℚ) / 1000 <= qO rot (.face F)) /\
  ((∃ v : Fin n,F ∈ qj rot v /\
    (q0 rot v = [3,3,3,5] \/ q0 rot v = [3,3,3,7] \/ q0 rot v = [3,3,4,7])) ->
   (15 : ℚ) / 1000 <= qO rot (.face F)) := by
 have hbase := jI rot q7 q1 qc hF11
 have hp1_ge : -(22 : ℚ) / 1000 <= ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
  have hnn := Finset.sum_nonneg hbase.1
  linarith [hbase.2]
 have hp2_nn : ∀ v : Fin n,0 <= cv rot v * z9 rot v (.face F) := fun v =>
  (wd rot q7 q1 qA qv qc v hF11).1
 refine ⟨?_,?_⟩
 .
  rintro ⟨v,hv⟩
  have hv23 := (wd rot q7 q1 qA qv qc v hF11).2.1 hv
  have hs := hv23.trans (Finset.single_le_sum (fun w _ => hp2_nn w) (_mU v))
  rw[zv];linarith
 .
  rintro ⟨v,hv,hstr⟩
  have hv37 := (wd rot q7 q1 qA qv qc v hF11).2.2 hv hstr
  have hs := hv37.trans (Finset.single_le_sum (fun w _ => hp2_nn w) (_mU v))
  rw[zv];linarith
lemma yv (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {d : G.Dart} (hdF : d ∈ q2 rot F)
  (hW : qZ (q0 rot d.fst) = true \/
     z0 (q0 rot d.fst) = true \/
     z4 (q0 rot d.fst) = true) :
  (5 : ℚ) / 1000 <= qO rot (.face F) := by
 have hbase := jI rot q7 q1 qc hF11
 set Bd := (q2 rot F).filter (fun e => q0 rot e.fst = [3,11,13] /\ qk rot e.fst = true)
 set Cd := (q2 rot F).filter (fun e => q0 rot e.fst = [3,11,11])
 have hp2_nn : 0 <= ∑ v : Fin n,cv rot v * z9 rot v (.face F) :=
  Finset.sum_nonneg fun v _ => (wd rot q7 q1 qA qv qc v hF11).1
 have hW_lb : ∀ e ∈ q2 rot F,
   (qZ (q0 rot e.fst) = true -> (27 : ℚ) / 1000 <= cv rot e.fst * q5 rot e) /\
   (z0 (q0 rot e.fst) = true -> (15 : ℚ) / 1000 <= cv rot e.fst * q5 rot e) /\
   (z4 (q0 rot e.fst) = true -> (14 : ℚ) / 1000 <= cv rot e.fst * q5 rot e) := by
  intro e heF
  have he11 : _fz rot e = 11 := by rw[← qa,(q3 rot F e).mp heF,hF11]
  have h11m : 11 ∈ q0 rot e.fst := (qu rot e.fst 11).mpr ⟨e,rfl,he11⟩
  have ht := qE jp (qc e.fst)
  simp only[decide_eq_true h11m,Bool.not_true,Bool.false_eq_true,↓reduceIte,
   List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
  have hts : (let w : ℤ := qN (q0 rot e.fst) (qk rot e.fst) (qf rot e.fst) 11
    if qZ (q0 rot e.fst) then qp (q0 rot e.fst) w 84 27 1000
    else if z0 (q0 rot e.fst) then qp (q0 rot e.fst) w 84 15 1000
    else if z4 (q0 rot e.fst) then qp (q0 rot e.fst) w 84 14 1000
    else true) = true := by
   have h1' : (let w : ℤ := qN (q0 rot e.fst) (qk rot e.fst) (qf rot e.fst) 11
     if qZ (q0 rot e.fst) then qp (q0 rot e.fst) w 84 27 1000
     else if z0 (q0 rot e.fst) then qp (q0 rot e.fst) w 84 15 1000
     else if z4 (q0 rot e.fst) then qp (q0 rot e.fst) w 84 14 1000
     else if q0 rot e.fst == [3,11,11] then qp (q0 rot e.fst) w 84 279 100000
     else if q0 rot e.fst == [3,11,13] then
      if qk rot e.fst then qp (q0 rot e.fst) w 84 (-361) 100000
      else qp (q0 rot e.fst) w 84 (-121) 100000
     else if j5 (q0 rot e.fst) then qp (q0 rot e.fst) w 84 (-200) 100000
     else false) = true := by
    cases qk rot e.fst <;> cases qf rot e.fst <;>
     [exact ht.1.1;exact ht.1.2;exact ht.2.1;exact ht.2.2]
   split_ifs at h1' ⊢ <;> first | exact h1' | rfl
  have hw_eq : cv rot e.fst * q5 rot e =
    (((qN (q0 rot e.fst) (qk rot e.fst) (qf rot e.fst) 11 : ℤ) : ℚ) / (84 : ℤ)) *
     cv rot e.fst := by
   unfold q5 zk;rw[he11];push_cast;ring
  refine ⟨?_,?_,?_⟩
  .
   intro h1;simp only[h1,↓reduceIte] at hts
   have hg := ql rot e.fst (qc e.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
  .
   intro h2
   have h1f : qZ (q0 rot e.fst) = false := by
    have hL : q0 rot e.fst = [4,5,11] := by simpa[z0] using h2
    simp [qZ,hL]
   simp only[h1f,h2,Bool.false_eq_true,↓reduceIte] at hts
   have hg := ql rot e.fst (qc e.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
  .
   intro h3
   have hL : q0 rot e.fst = [3,7,11] \/ q0 rot e.fst = [3,8,11] \/
     q0 rot e.fst = [3,9,11] \/ q0 rot e.fst = [3,10,11] := by
    simpa[z4,or_assoc] using h3
   have h1f : qZ (q0 rot e.fst) = false := by
    rcases hL with h | h | h | h <;> simp [qZ,h]
   have h2f : z0 (q0 rot e.fst) = false := by
    rcases hL with h | h | h | h <;> simp [z0,h]
   simp only[h1f,h2f,h3,Bool.false_eq_true,↓reduceIte] at hts
   have hg := ql rot e.fst (qc e.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
 have hnotBC_of_W : ∀ e ∈ q2 rot F,
   (qZ (q0 rot e.fst) = true \/ z0 (q0 rot e.fst) = true \/
    z4 (q0 rot e.fst) = true) -> e ∈ q2 rot F \ (Bd ∪ Cd) := by
  intro e heF heW
  refine Finset.mem_sdiff.mpr ⟨heF,fun hmem => ?_⟩
  rcases _mV.mp hmem with hB | hC
  .
   have hL := (_mF.mp hB).2.1
   rcases heW with h | h | h <;> simp [qZ,z0,z4,hL] at h
  .
   have hL := (_mF.mp hC).2
   rcases heW with h | h | h <;> simp [qZ,z0,z4,hL] at h
 have hd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
 rcases hW with hW1 | hW2 | hW3
 .
  have hd_sdiff := hnotBC_of_W d hdF (Or.inl hW1)
  have h27 := (hW_lb d hdF).1 hW1
  have hle := Finset.single_le_sum hbase.1 hd_sdiff
  rw[zv];linarith [hbase.2]
 ·
  have hL : q0 rot d.fst = [4,5,11] := by simpa[z0] using hW2
  have hr := qe rot q7 q1 hL
  have hex_e : ∃ e ∈ q2 rot F,e ≠ d /\ 5 ∈ q0 rot e.fst := by
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
   . omega
   . omega
   .
    refine ⟨(_fs rot).symm d,qn rot F hdF,?_,?_⟩
    .
     intro heq
     have heq' : _fs rot d = d := by
      calc
       _fs rot d = _fs rot ((_fs rot).symm d) := by rw[heq]
       _ = d := qs (_fs rot) d
     have := qB rot d (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq')
     omega
    . rw[← h2,← qw];exact zz rot q1 _
   .
    refine ⟨_fs rot d,q9 rot F hdF,?_,?_⟩
    .
     intro heq
     have := qB rot d (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq)
     omega
    . rw[← h1,← q8];exact z3 rot q1 _
  obtain ⟨e,heF,hed,h5e⟩ := hex_e
  have he11 : _fz rot e = 11 := by rw[← qa,(q3 rot F e).mp heF,hF11]
  have h11e : 11 ∈ q0 rot e.fst := (qu rot e.fst 11).mpr ⟨e,rfl,he11⟩
  have hadm_e := qE w4 (qc e.fst)
  have hLe : q0 rot e.fst = [3,5,11] \/ q0 rot e.fst = [4,5,11] := by
   have hc5 : 1 <= (q0 rot e.fst).count 5 := List.count_pos_iff.mpr h5e
   have hc11 : 1 <= (q0 rot e.fst).count 11 := List.count_pos_iff.mpr h11e
   simp only[_bA,_bO,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not,_bE] at hadm_e
   rcases hadm_e.1.2 with (h | h) | h
   . omega
   . exact Or.inl h
   . exact Or.inr h
  have he_ge15 : (15 : ℚ) / 1000 <= cv rot e.fst * q5 rot e := by
   rcases hLe with h | h
   . linarith [(hW_lb e heF).1 (by simp [qZ,h])]
   . exact (hW_lb e heF).2.1 (by simp [z0,h])
  have he_sdiff : e ∈ q2 rot F \ (Bd ∪ Cd) := by
   rcases hLe with h | h
   . exact hnotBC_of_W e heF (Or.inl (by simp [qZ,h]))
   . exact hnotBC_of_W e heF (Or.inr (Or.inl (by simp [z0,h])))
  have hd_sdiff := hnotBC_of_W d hdF (Or.inr (Or.inl hW2))
  have hsub : ({d,e} : Finset G.Dart) ⊆ q2 rot F \ (Bd ∪ Cd) := by
   intro x hx;simp only[_mN,_mS] at hx
   rcases hx with rfl | rfl <;> assumption
  have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hbase.1 x hx)
  rw[Finset.sum_pair hed.symm] at hsum2
  have hd_ge15 := (hW_lb d hdF).2.1 hW2
  rw[zv];linarith [hbase.2]
 ·
  have hL : ∃ a,7 <= a /\ a <= 10 /\ q0 rot d.fst = [3,a,11] := by
   simp only[z4,_bO,_bE] at hW3
   rcases hW3 with ((h | h) | h) | h
   . exact ⟨7,by omega,by omega,h⟩
   . exact ⟨8,by omega,by omega,h⟩
   . exact ⟨9,by omega,by omega,h⟩
   . exact ⟨10,by omega,by omega,h⟩
  obtain ⟨a,ha7,ha10,hLa⟩ := hL
  have hr := qe rot q7 q1 hLa
  have hex_e : ∃ e ∈ q2 rot F,e ≠ d /\ a ∈ q0 rot e.fst := by
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
   . omega
   . omega
   .
    refine ⟨(_fs rot).symm d,qn rot F hdF,?_,?_⟩
    .
     intro heq
     have heq' : _fs rot d = d := by
      calc
       _fs rot d = _fs rot ((_fs rot).symm d) := by rw[heq]
       _ = d := qs (_fs rot) d
     have := qB rot d (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq')
     omega
    . rw[← h2,← qw];exact zz rot q1 _
   .
    refine ⟨_fs rot d,q9 rot F hdF,?_,?_⟩
    .
     intro heq
     have := qB rot d (i := 1) (j := 0) (by omega) (by omega) (by simpa using heq)
     omega
    . rw[← h1,← q8];exact z3 rot q1 _
  obtain ⟨e,heF,hed,hae⟩ := hex_e
  have he11 : _fz rot e = 11 := by rw[← qa,(q3 rot F e).mp heF,hF11]
  have h11e : 11 ∈ q0 rot e.fst := (qu rot e.fst 11).mpr ⟨e,rfl,he11⟩
  have hadm_e := qE w4 (qc e.fst)
  have heW3 : z4 (q0 rot e.fst) = true := by
   have hc11 : 1 <= (q0 rot e.fst).count 11 := List.count_pos_iff.mpr h11e
   have hany : (q0 rot e.fst).any (fun k => decide (7 <= k /\ k <= 10)) = true :=
    List.any_eq_true.mpr ⟨a,hae,decide_eq_true ⟨ha7,ha10⟩⟩
   simp only[_bA,_bO,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hadm_e
   rcases hadm_e.2 with (h | h) | h
   . omega
   . rw[h] at hany;simp at hany
   . exact h
  have hd_sdiff := hnotBC_of_W d hdF (Or.inr (Or.inr hW3))
  have he_sdiff := hnotBC_of_W e heF (Or.inr (Or.inr heW3))
  have hsub : ({d,e} : Finset G.Dart) ⊆ q2 rot F \ (Bd ∪ Cd) := by
   intro x hx;simp only[_mN,_mS] at hx
   rcases hx with rfl | rfl <;> assumption
  have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hbase.1 x hx)
  rw[Finset.sum_pair hed.symm] at hsum2
  have hd_ge14 := (hW_lb d hdF).2.2 hW3
  have he_ge14 := (hW_lb e heF).2.2 heW3
  rw[zv];linarith [hbase.2]
lemma qi (rot : _P G)
  (q1 : _HR rot)
  {d : G.Dart} (hdeg4 : (q0 rot d.fst).length = 4) :
  rot (rot (rot d)) = rot.symm d /\
  rot.symm (rot.symm d) = rot (rot d) /\
  rot (rot d) ≠ d /\ rot (rot d) ≠ rot d /\ rot (rot d) ≠ rot.symm d /\
  [_fz rot d,_fz rot (rot d),_fz rot (rot (rot d)),_fz rot (rot.symm d)].Perm
   (q0 rot d.fst) := by
 have hd4 : Nat.card (G.neighborSet d.fst) = 4 := by rw[← zq,hdeg4]
 have hcyc : rot^[4] d = d := by have h := zx rot q1 d;rw[hd4] at h;exact h
 have h3 : rot (rot (rot d)) = rot.symm d := by
  calc
   rot (rot (rot d)) = rot.symm (rot (rot (rot (rot d)))) := (qD rot _).symm
   _ = rot.symm d := congrArg rot.symm hcyc
 have h2s : rot.symm (rot.symm d) = rot (rot d) := by
  calc
   rot.symm (rot.symm d) = rot.symm (rot (rot (rot d))) := by rw[← h3]
   _ = rot (rot d) := qD rot _
 have hinj : ∀ {i j : ℕ},i < 4 -> j < 4 -> rot^[i] d = rot^[j] d -> i = j := fun hi hj h =>
  zI rot q1 d (by omega) (by omega) h
 have h20 : rot (rot d) ≠ d := fun h => by have := hinj (i := 2) (j := 0) (by omega) (by omega) h;omega
 have h21 : rot (rot d) ≠ rot d := fun h => by have := hinj (i := 2) (j := 1) (by omega) (by omega) h;omega
 have h23 : rot (rot d) ≠ rot.symm d := fun h => by
  rw[← h3] at h;have := hinj (i := 2) (j := 3) (by omega) (by omega) h;omega
 have h01 : d ≠ rot d := fun h => by have := hinj (i := 0) (j := 1) (by omega) (by omega) h;omega
 have h03 : d ≠ rot.symm d := fun h => by
  rw[← h3] at h;have := hinj (i := 0) (j := 3) (by omega) (by omega) h;omega
 have h13 : rot d ≠ rot.symm d := fun h => by
  rw[← h3] at h;have := hinj (i := 1) (j := 3) (by omega) (by omega) h;omega
 have hsub : ({d,rot d,rot (rot d),rot.symm d} : Finset G.Dart) ⊆ qd G d.fst := by
  intro e he;simp only[_mN,_mS] at he
  rcases he with rfl | rfl | rfl | rfl
  . exact (q6 _ _).mpr rfl
  . exact (q6 _ _).mpr (qx rot q1 d)
  . exact (q6 _ _).mpr (by rw[qx rot q1,qx rot q1])
  . exact (q6 _ _).mpr (qg rot q1 d)
 have hcard : ({d,rot d,rot (rot d),rot.symm d} : Finset G.Dart).card = 4 := by
  rw[Finset.card_insert_of_notMem (by simp [h01,h20.symm,h03]),
   Finset.card_insert_of_notMem (by simp [h21.symm,h13]),Finset.card_pair h23]
 have heq : qd G d.fst = {d,rot d,rot (rot d),rot.symm d} :=
  (Finset.eq_of_subset_of_card_le hsub (by rw[wu,hd4,hcard])).symm
 have hms : (qd G d.fst).val.map (_fz rot) =
   ({_fz rot d,_fz rot (rot d),_fz rot (rot (rot d)),_fz rot (rot.symm d)} : Multiset ℕ) := by
  rw[heq];simp [h01,h20.symm,h03,h21.symm,h13,h23]
 have hsort : ((q0 rot d.fst : Multiset ℕ)) = (qd G d.fst).val.map (_fz rot) :=
  Multiset.sort_eq _ _
 have hperm : [_fz rot d,_fz rot (rot d),_fz rot (rot (rot d)),_fz rot (rot.symm d)].Perm
   (q0 rot d.fst) := by
  rw[← Multiset.coe_eq_coe,hsort,hms];rfl
 exact ⟨h3,h2s,h20,h21,h23,hperm⟩
lemma qb (rot : _P G) {v : Fin n} {x : G.Dart}
  (hf : x.fst = v) {k : ℕ} (hs : _fz rot x = k) : 1 <= (q0 rot v).count k :=
 List.count_pos_iff.mpr ((qu rot v k).mpr ⟨x,hf,hs⟩)
lemma qX (rot : _P G) {v : Fin n} {x y : G.Dart}
  (hxf : x.fst = v) (hyf : y.fst = v) (hne : x ≠ y) {k : ℕ}
  (hxs : _fz rot x = k) (hys : _fz rot y = k) : 2 <= (q0 rot v).count k := by
 rw[ws]
 have hsub : ({x,y} : Finset G.Dart) ⊆ (qd G v).filter (fun e => _fz rot e = k) := by
  intro e he;simp only[_mN,_mS] at he
  rcases he with rfl | rfl
  . exact _mF.mpr ⟨(q6 v _).mpr hxf,hxs⟩
  . exact _mF.mpr ⟨(q6 v _).mpr hyf,hys⟩
 linarith [Finset.card_le_card hsub,Finset.card_pair hne]
lemma y8 (rot : _P G) {v : Fin n} {x y z : G.Dart}
  (hxf : x.fst = v) (hyf : y.fst = v) (hzf : z.fst = v)
  (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {k : ℕ}
  (hxs : _fz rot x = k) (hys : _fz rot y = k) (hzs : _fz rot z = k) :
  3 <= (q0 rot v).count k := by
 rw[ws]
 have hsub : ({x,y,z} : Finset G.Dart) ⊆ (qd G v).filter (fun e => _fz rot e = k) := by
  intro e he;simp only[_mN,_mS] at he
  rcases he with rfl | rfl | rfl
  . exact _mF.mpr ⟨(q6 v _).mpr hxf,hxs⟩
  . exact _mF.mpr ⟨(q6 v _).mpr hyf,hys⟩
  . exact _mF.mpr ⟨(q6 v _).mpr hzf,hzs⟩
 have hc : ({x,y,z} : Finset G.Dart).card = 3 := by
  rw[Finset.card_insert_of_notMem (by simp [hxy,hxz]),Finset.card_pair hyz]
 linarith [Finset.card_le_card hsub]
lemma zZ (rot : _P G) {F : qR rot} {d : G.Dart}
  (hdF : d ∈ q2 rot F) (h3 : _fz rot (rot d) = 3) :
  let t := _fs rot (rot d)
  _fz rot t = 3 /\
  qM rot t = F /\
  _fs rot t = d.symm /\
  rot.symm t = (rot d).symm /\
  qy rot (rot.symm t) = qy rot (rot (rot d)) /\
  _fz rot (rot.symm t) = _fz rot (rot (rot d)) /\
  t.symm = rot.symm (rot.symm (_fs rot d)) /\
  qy rot (rot t) = qy rot (rot.symm (rot.symm (_fs rot d))) /\
  _fz rot (rot t) = _fz rot (rot.symm (rot.symm (_fs rot d))) := by
 intro t
 have ht3 : _fz rot t = 3 := by rw[qo,h3]
 have hft : _fs rot t = d.symm := by
  have hcyc := qq rot d.symm
  have hsz : _fz rot d.symm = 3 := by rw[← qh,h3]
  have hfs : _fs rot d.symm = rot d := by
   change rot d.symm.symm = rot d;rw[SimpleGraph.Dart.symm_symm]
  rw[hsz,Function.iterate_succ_apply,hfs,Function.iterate_succ_apply'] at hcyc
  simpa[t] using hcyc
 have hopp : qM rot t = F := by
  unfold qM;rw[hft,SimpleGraph.Dart.symm_symm]
  exact (q3 rot F d).mp hdF
 have hrs : rot.symm t = (rot d).symm := qz rot (rot d)
 have hfrs : qy rot (rot.symm t) = qy rot (rot (rot d)) := by
  rw[hrs,← zA]
 have hsrs : _fz rot (rot.symm t) = _fz rot (rot (rot d)) := by
  rw[hrs,← qh]
 have hts : t.symm = rot.symm (rot.symm (_fs rot d)) := by
  have h1 : rot t.symm = rot.symm (_fs rot d) := by
   rw[qz];exact hft
  calc
   t.symm = rot.symm (rot t.symm) := (qD rot _).symm
   _ = rot.symm (rot.symm (_fs rot d)) := congrArg rot.symm h1
 have hfr : qy rot (rot t) = qy rot (rot.symm (rot.symm (_fs rot d))) := by
  rw[zA,hts]
 have hsr : _fz rot (rot t) = _fz rot (rot.symm (rot.symm (_fs rot d))) := by
  rw[qh,hts]
 exact ⟨ht3,hopp,hft,hrs,hfrs,hsrs,hts,hfr,hsr⟩
lemma y9 (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {F : qR rot} {d : G.Dart}
  (hdF : d ∈ q2 rot F) (h4 : _fz rot (rot d) = 4) :
  let s₁ := _fs rot (rot d)
  let s₂ := _fs rot s₁
  _fz rot s₁ = 4 /\ _fz rot s₂ = 4 /\
  _fs rot s₂ = d.symm /\
  qy rot ((_fs rot)^[2] s₁).symm = F /\
  qy rot (_fs rot s₂).symm = F /\
  F ∈ z1 rot s₁ /\ F ∈ z1 rot s₂ /\
  qP rot s₁ (rot.symm s₁) = F /\
  qP rot s₂ (rot s₂) = F /\
  rot.symm s₁ = (rot d).symm /\
  qy rot (rot.symm s₁) = qy rot (rot (rot d)) /\
  _fz rot (rot.symm s₁) = _fz rot (rot (rot d)) /\
  qy rot (rot.symm s₂) = qy rot (rot s₁) /\
  _fz rot (rot.symm s₂) = _fz rot (rot s₁) /\
  qy rot (rot s₂) = qy rot (rot.symm (rot.symm (_fs rot d))) /\
  _fz rot (rot s₂) = _fz rot (rot.symm (rot.symm (_fs rot d))) := by
 intro s₁ s₂
 have hs1 : _fz rot s₁ = 4 := by rw[qo,h4]
 have hs2 : _fz rot s₂ = 4 := by rw[qo,hs1]
 have hfs2 : _fs rot s₂ = d.symm := by
  have hcyc := qq rot d.symm
  have hsz : _fz rot d.symm = 4 := by rw[← qh,h4]
  have hfs : _fs rot d.symm = rot d := by
   change rot d.symm.symm = rot d;rw[SimpleGraph.Dart.symm_symm]
  rw[hsz,Function.iterate_succ_apply,hfs,Function.iterate_succ_apply',
   Function.iterate_succ_apply'] at hcyc
  simpa[s₁,s₂] using hcyc
 have hf2 : qy rot (_fs rot s₂).symm = F := by
  rw[hfs2,SimpleGraph.Dart.symm_symm];exact (q3 rot F d).mp hdF
 have hf1 : qy rot ((_fs rot)^[2] s₁).symm = F := by
  simpa[s₂,Function.iterate_succ_apply'] using hf2
 have hfl1 : F ∈ z1 rot s₁ := by
  simp only[z1,_mN,_mS];right;exact hf1.symm
 have hfl2 : F ∈ z1 rot s₂ := by
  simp only[z1,_mN,_mS];left;exact hf2.symm
 have hadj1 : qP rot s₁ (rot.symm s₁) = F := by
  unfold qP;rw[if_neg (zy rot q7 q1 s₁)];exact hf1
 have hadj2 : qP rot s₂ (rot s₂) = F := by
  unfold qP;rw[if_pos rfl];exact hf2
 have hrs1 : rot.symm s₁ = (rot d).symm := qz rot (rot d)
 have hfrs1 : qy rot (rot.symm s₁) = qy rot (rot (rot d)) := by rw[hrs1,← zA]
 have hsrs1 : _fz rot (rot.symm s₁) = _fz rot (rot (rot d)) := by rw[hrs1,← qh]
 have hfrs2 : qy rot (rot.symm s₂) = qy rot (rot s₁) := by
  rw[qz,← zA]
 have hsrs2 : _fz rot (rot.symm s₂) = _fz rot (rot s₁) := by
  rw[qz,← qh]
 have hs2s : s₂.symm = rot.symm (rot.symm (_fs rot d)) := by
  have h1 : rot s₂.symm = rot.symm (_fs rot d) := by rw[qz];exact hfs2
  calc
   s₂.symm = rot.symm (rot s₂.symm) := (qD rot _).symm
   _ = rot.symm (rot.symm (_fs rot d)) := congrArg rot.symm h1
 have hfr2 : qy rot (rot s₂) = qy rot (rot.symm (rot.symm (_fs rot d))) := by
  rw[zA,hs2s]
 have hsr2 : _fz rot (rot s₂) = _fz rot (rot.symm (rot.symm (_fs rot d))) := by
  rw[qh,hs2s]
 exact ⟨hs1,hs2,hfs2,hf1,hf2,hfl1,hfl2,hadj1,hadj2,hrs1,hfrs1,hsrs1,hfrs2,hsrs2,hfr2,hsr2⟩
lemma zn (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {t : G.Dart} (hTS : qL (q0 rot t.fst) = true) (ht3 : _fz rot t = 3) (hopp : qM rot t = F) :
  F ∈ qj rot t.fst := by
 unfold qj;rw[if_pos hTS]
 refine _mF.mpr ⟨_mB.mpr ⟨t,(q6 _ _).mpr rfl,?_⟩,Or.inl hF11⟩
 rw[if_neg (by omega)];simp [hopp]
lemma wo (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {q : G.Dart} (hTS : qL (q0 rot q.fst) = true) (hq4 : _fz rot q = 4) (hfl : F ∈ z1 rot q) :
  F ∈ qj rot q.fst := by
 unfold qj;rw[if_pos hTS]
 refine _mF.mpr ⟨_mB.mpr ⟨q,(q6 _ _).mpr rfl,?_⟩,Or.inl hF11⟩
 rw[if_pos hq4];exact hfl
lemma wf (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {t : G.Dart} {a : ℕ} (hL : q0 rot t.fst = [3,4,a]) (ha5 : 5 <= a) (ha41 : a <= 41)
  (ht3 : _fz rot t = 3) (hopp : qM rot t = F) :
  F ∈ qj rot t.fst := by
 have hTS : qL (q0 rot t.fst) = false := by
  rw[hL];simp only[qL,List.all_cons,List.all_nil,Bool.and_true];simp;omega
 unfold qj;rw[if_neg (by simp [hTS]),hL];dsimp only
 unfold zo
 rw[if_neg (by omega)]
 by_cases ha6 : a = 6
 .
  subst ha6;rw[if_pos ⟨rfl,rfl,rfl⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨t,(q6 _ _).mpr rfl,?_⟩,hF11⟩
  rw[if_pos ht3];simp [hopp]
 .
  rw[if_neg (by omega),if_pos ⟨rfl,rfl,ha5,ha41⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨t,(q6 _ _).mpr rfl,?_⟩,hF11⟩
  rw[if_pos ht3];simp [hopp]
lemma w3 (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {q t : G.Dart} {a : ℕ} (hL : q0 rot q.fst = [3,4,a]) (ha5 : 5 <= a) (ha41 : a <= 41)
  (hq4 : _fz rot q = 4) (ht3 : _fz rot t = 3) (htf : t.fst = q.fst)
  (hfl : qP rot q t = F) :
  F ∈ qj rot q.fst := by
 have hTS : qL (q0 rot q.fst) = false := by
  rw[hL];simp only[qL,List.all_cons,List.all_nil,Bool.and_true];simp;omega
 unfold qj;rw[if_neg (by simp [hTS]),hL];dsimp only
 unfold zo
 rw[if_neg (by omega)]
 by_cases ha6 : a = 6
 .
  subst ha6;rw[if_pos ⟨rfl,rfl,rfl⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨q,(q6 _ _).mpr rfl,?_⟩,hF11⟩
  rw[if_neg (by omega),if_pos hq4]
  unfold qP at hfl
  simp only[z1,_mN,_mS]
  split_ifs at hfl
  . left;exact hfl.symm
  . right;exact hfl.symm
 .
  rw[if_neg (by omega),if_pos ⟨rfl,rfl,ha5,ha41⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨q,(q6 _ _).mpr rfl,?_⟩,hF11⟩
  rw[if_neg (by omega),if_pos hq4]
  exact _mI.mpr ⟨t,_mF.mpr ⟨(q6 _ _).mpr htf,ht3⟩,hfl⟩
lemma zw (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {t : G.Dart} (hL : q0 rot t.fst = [3,3,11] \/ q0 rot t.fst = [3,3,12] \/
   q0 rot t.fst = [3,3,3,11] \/ q0 rot t.fst = [3,3,3,12])
  (ht3 : _fz rot t = 3) (hopp : qM rot t = F) :
  F ∈ qj rot t.fst := by
 rcases hL with h | h | h | h
 .
  unfold qj;rw[if_neg (by simp [qL,h]),h];dsimp only[zo]
  rw[if_pos ⟨rfl,rfl,Or.inl rfl⟩]
  exact _mF.mpr ⟨_mI.mpr ⟨t,_mF.mpr ⟨(q6 _ _).mpr rfl,ht3⟩,hopp⟩,hF11⟩
 .
  unfold qj;rw[if_neg (by simp [qL,h]),h];dsimp only[zo]
  rw[if_pos ⟨rfl,rfl,Or.inr rfl⟩]
  exact _mF.mpr ⟨_mI.mpr ⟨t,_mF.mpr ⟨(q6 _ _).mpr rfl,ht3⟩,hopp⟩,hF11⟩
 .
  unfold qj;rw[if_neg (by simp [qL,h]),h];dsimp only[zl]
  rw[if_neg (by omega),if_pos ⟨rfl,rfl,rfl,Or.inl rfl⟩]
  exact _mF.mpr ⟨_mI.mpr ⟨t,_mF.mpr ⟨(q6 _ _).mpr rfl,ht3⟩,hopp⟩,hF11⟩
 .
  unfold qj;rw[if_neg (by simp [qL,h]),h];dsimp only[zl]
  rw[if_neg (by omega),if_pos ⟨rfl,rfl,rfl,Or.inr rfl⟩]
  exact _mF.mpr ⟨_mI.mpr ⟨t,_mF.mpr ⟨(q6 _ _).mpr rfl,ht3⟩,hopp⟩,hF11⟩
lemma jw (rot : _P G)
  (q1 : _HR rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {t : G.Dart} {a : ℕ} (hL : q0 rot t.fst = [3,3,3,a]) (ha5 : 5 <= a) (ha10 : a <= 10)
  (ha_opp : _fz rot (rot (rot t)) = a) (hopp : qM rot t = F) :
  F ∈ qj rot t.fst := by
 have hdeg4 : (q0 rot t.fst).length = 4 := by rw[hL];rfl
 have hrr : rot (rot (rot (rot t))) = t := by
  have h := (qi rot q1 hdeg4).1
  rw[h,qs]
 have hp_fst : (rot (rot t)).fst = t.fst := by rw[qx rot q1,qx rot q1]
 have hTS : qL (q0 rot t.fst) = false := by
  rw[hL];simp only[qL,List.all_cons,List.all_nil,Bool.and_true];simp;omega
 unfold qj;rw[if_neg (by simp [hTS]),hL];dsimp only[zl]
 by_cases ha5' : a = 5
 .
  subst ha5';rw[if_pos ⟨rfl,rfl,rfl,rfl⟩]
  refine _mF.mpr ⟨_mI.mpr ⟨rot (rot t),
   _mF.mpr ⟨(q6 _ _).mpr hp_fst,ha_opp⟩,?_⟩,Or.inl hF11⟩
  rw[hrr,hopp]
 .
  rw[if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl,rfl,by omega,ha10⟩]
  refine _mF.mpr ⟨_mI.mpr ⟨rot (rot t),
   _mF.mpr ⟨(q6 _ _).mpr hp_fst,ha_opp⟩,?_⟩,Or.inl hF11⟩
  rw[hrr,hopp]
lemma j1 (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {q : G.Dart} (hL : q0 rot q.fst = [3,4,6]) (hq4 : _fz rot q = 4) (hfl : F ∈ z1 rot q) :
  F ∈ qj rot q.fst := by
 unfold qj;rw[if_neg (by simp [qL,hL]),hL];dsimp only[zo]
 rw[if_neg (by omega),if_pos ⟨rfl,rfl,rfl⟩]
 refine _mF.mpr ⟨_mB.mpr ⟨q,(q6 _ _).mpr rfl,?_⟩,hF11⟩
 rw[if_neg (by omega),if_pos hq4];exact hfl
lemma wV (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {q : G.Dart} (hL : q0 rot q.fst = [3,3,4,6]) (hq4 : _fz rot q = 4)
  (h6 : _fz rot (rot q) = 6 \/ _fz rot (rot.symm q) = 6) (hfl : F ∈ z1 rot q) :
  F ∈ qj rot q.fst := by
 unfold qj;rw[if_neg (by simp [qL,hL]),hL];dsimp only[zl]
 rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl,rfl,rfl⟩]
 refine _mF.mpr ⟨_mB.mpr ⟨q,_mF.mpr ⟨(q6 _ _).mpr rfl,hq4⟩,?_⟩,hF11⟩
 rcases h6 with h | h
 . rw[if_pos h];exact Finset.mem_union_right _ hfl
 .
  split_ifs
  . exact Finset.mem_union_right _ hfl
  . exact Finset.mem_union_right _ hfl
lemma wa (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {q : G.Dart} {a : ℕ} (hL : q0 rot q.fst = [3,3,4,a]) (ha : a = 5 \/ a = 6 \/ a = 7)
  (hq4 : _fz rot q = 4)
  (hside : (_fz rot (rot q) = a /\ qM rot (rot.symm q) = F) \/
       (_fz rot (rot.symm q) = a /\ qM rot (rot q) = F)) :
  F ∈ qj rot q.fst := by
 have hTS : qL (q0 rot q.fst) = false := by
  rw[hL];rcases ha with rfl | rfl | rfl <;> decide
 have hcnt_a : (q0 rot q.fst).count a = 1 := by
  rw[hL];rcases ha with rfl | rfl | rfl <;> decide
 have hnotboth : _fz rot (rot q) = a -> _fz rot (rot.symm q) = a -> False := fun h1 h2 => by
  have := qt rot q7 q1 q h1 h2;omega
 unfold qj;rw[if_neg (by simp [hTS]),hL];dsimp only[zl]
 rcases ha with rfl | rfl | rfl
 .
  rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
   if_pos ⟨rfl,rfl,rfl,Or.inl rfl⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨q,_mF.mpr ⟨(q6 _ _).mpr rfl,hq4⟩,?_⟩,hF11⟩
  rcases hside with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . rw[if_pos h1];simp [h2]
  . rw[if_neg (fun h => hnotboth h h1),if_pos h1];simp [h2]
 .
  rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl,rfl,rfl⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨q,_mF.mpr ⟨(q6 _ _).mpr rfl,hq4⟩,?_⟩,hF11⟩
  rcases hside with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . rw[if_pos h1];exact Finset.mem_union_left _ (by simp [h2])
  . rw[if_neg (fun h => hnotboth h h1),if_pos h1];exact Finset.mem_union_left _ (by simp [h2])
 .
  rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
   if_pos ⟨rfl,rfl,rfl,Or.inr rfl⟩]
  refine _mF.mpr ⟨_mB.mpr ⟨q,_mF.mpr ⟨(q6 _ _).mpr rfl,hq4⟩,?_⟩,hF11⟩
  rcases hside with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . rw[if_pos h1];simp [h2]
  . rw[if_neg (fun h => hnotboth h h1),if_pos h1];simp [h2]
lemma wW (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {q : G.Dart} (hL : q0 rot q.fst = [3,3,4,5]) (hq4 : _fz rot q = 4)
  (hside : (_fz rot (rot q) = 5 /\ qP rot q (rot.symm q) = F) \/
       (_fz rot (rot.symm q) = 5 /\ qP rot q (rot q) = F)) :
  F ∈ qj rot q.fst := by
 have hcnt5 : (q0 rot q.fst).count 5 = 1 := by rw[hL];decide
 have hnotboth : _fz rot (rot q) = 5 -> _fz rot (rot.symm q) = 5 -> False := fun h1 h2 => by
  have := qt rot q7 q1 q h1 h2;omega
 unfold qj;rw[if_neg (by simp [qL,hL]),hL];dsimp only[zl]
 rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
  if_pos ⟨rfl,rfl,rfl,Or.inl rfl⟩]
 refine _mF.mpr ⟨_mB.mpr ⟨q,_mF.mpr ⟨(q6 _ _).mpr rfl,hq4⟩,?_⟩,hF11⟩
 rcases hside with ⟨h1,h2⟩ | ⟨h1,h2⟩
 . rw[if_pos h1];simp [h2]
 . rw[if_neg (fun h => hnotboth h h1),if_pos h1];simp [h2]
lemma j2 (rot : _P G) {F : qR rot} (hF11 : q4 rot F = 11)
  {q h : G.Dart} (hL : q0 rot q.fst = [4,5,6]) (hq4 : _fz rot q = 4)
  (hh6 : _fz rot h = 6) (hhf : h.fst = q.fst) (hfl : qP rot q h = F) :
  F ∈ qj rot q.fst := by
 unfold qj;rw[if_neg (by simp [qL,hL]),hL];dsimp only[zo]
 rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
  if_pos ⟨rfl,rfl,rfl⟩]
 refine _mF.mpr ⟨_mB.mpr ⟨q,_mF.mpr ⟨(q6 _ _).mpr rfl,hq4⟩,?_⟩,hF11⟩
 exact _mI.mpr ⟨h,_mF.mpr ⟨(q6 _ _).mpr hhf,hh6⟩,hfl⟩
lemma jx (rot : _P G)
  (q1 : _HR rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {t : G.Dart} (hL : q0 rot t.fst = [3,4,4,5])
  (ht3 : _fz rot t = 3) (hp5 : _fz rot (rot (rot t)) = 5) (hopp : qM rot t = F)
  (hA1 : zb (q0 rot (rot (rot t)).snd) = false)
  (hA2 : zb (q0 rot (rot t).snd) = false) :
  F ∈ qj rot t.fst := by
 have hsp : qf rot t.fst = true := by
  unfold qf;rw[decide_eq_true_eq]
  refine ⟨hL,t,rot (rot t),(q6 _ _).mpr rfl,
   (q6 _ _).mpr (by rw[qx rot q1,qx rot q1]),
   ht3,hp5,rfl,by rw[hopp,hF11],hA1,?_⟩
  rwa[qD]
 unfold qj;rw[if_neg (by simp [qL,hL]),hL];dsimp only[zl]
 rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
  if_pos ⟨rfl,rfl,rfl,rfl⟩,if_pos hsp]
 exact _mI.mpr ⟨t,_mF.mpr ⟨(q6 _ _).mpr rfl,ht3⟩,hopp⟩
lemma qI {L : List ℕ} (hL : L ∈ qr) :
  ((1 <= L.count 3 -> 2 <= L.count 11 -> L = [3,11,11]) /\
   (1 <= L.count 3 -> 2 <= L.count 12 -> False) /\
   (1 <= L.count 3 -> 1 <= L.count 12 -> 1 <= L.count 13 -> False) /\
   (1 <= L.count 3 -> 2 <= L.count 13 -> False) /\
   (1 <= L.count 3 -> 1 <= L.count 11 -> ∀ a ∈ L,14 <= a -> a <= 19 -> False) /\
   (1 <= L.count 3 -> 1 <= L.count 4 -> 1 <= L.count 12 -> L = [3,4,12]) /\
   (2 <= L.count 3 -> 1 <= L.count 12 -> L = [3,3,12] \/ L = [3,3,3,12]) /\
   (1 <= L.count 3 -> 1 <= L.count 4 -> 1 <= L.count 13 -> L = [3,4,13]) /\
   (1 <= L.count 3 -> 2 <= L.count 4 -> qL L = true \/ L = [3,4,4,5]) /\
   (1 <= L.count 3 -> 1 <= L.count 4 -> (∃ a ∈ L,13 <= a) -> L.length = 3) /\
   (1 <= L.count 3 -> 1 <= L.count 4 -> (∃ a ∈ L,6 <= a /\ a <= 12) ->
    L.length = 3 \/ (L.length = 4 /\ L.count 3 = 2))) /\
  ((2 <= L.count 3 -> 1 <= L.count 4 -> qL L = true \/ ∃ a,5 <= a /\ a <= 11 /\ L = [3,3,4,a]) /\
   (1 <= L.count 4 -> 2 <= (L.filter (fun a => decide (8 <= a /\ a <= 11))).length -> False) /\
   (2 <= L.count 3 -> 1 <= L.count 13 -> ∀ a ∈ L,4 <= a -> a <= 11 -> False) /\
   (2 <= L.count 3 -> 1 <= L.count 11 -> L = [3,3,11] \/ L = [3,3,3,11] \/ L = [3,3,4,11]) /\
   (1 <= L.count 4 -> 1 <= L.count 5 -> 1 <= L.count 6 -> L = [4,5,6]) /\
   (1 <= L.count 3 -> 1 <= L.count 4 -> 1 <= L.count 5 -> zp L = true) /\
   (2 <= L.count 3 -> 2 <= L.count 4 -> L = [3,3,4,4]) /\
   (2 <= L.count 3 -> 1 <= L.count 7 -> L = [3,3,7] \/ L = [3,3,3,7] \/ L = [3,3,4,7] \/ L = [3,3,5,7]) /\
   (1 <= L.count 3 -> 2 <= L.count 7 -> L = [3,7,7])) := by
 have h := qE w4 hL
 simp only[_bA] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,
  h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,_⟩,_⟩
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h1
  rcases h1 with (h | h) | h
  . omega
  . omega
  . exact h
 .
  intro a b;simp only[Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h2
  rcases h2 with h | h <;> omega
 .
  intro a b c;simp only[Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h3
  rcases h3 with (h | h) | h <;> omega
 .
  intro a b;simp only[Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h4
  rcases h4 with h | h <;> omega
 .
  intro a b x hx hx1 hx2
  have hany : L.any (fun k => decide (14 <= k /\ k <= 19)) = true := List.any_eq_true.mpr ⟨x,hx,decide_eq_true ⟨hx1,hx2⟩⟩
  simp only[Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h5
  rcases h5 with (h | h) | h
  . omega
  . omega
  . rw[h] at hany;simp at hany
 .
  intro a b c;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h6
  rcases h6 with ((h | h) | h) | h
  . omega
  . omega
  . omega
  . exact h
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h7
  rcases h7 with ((h | h) | h) | h
  . omega
  . omega
  . exact Or.inl h
  . exact Or.inr h
 .
  intro a b c;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h8
  rcases h8 with ((h | h) | h) | h
  . omega
  . omega
  . omega
  . exact h
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h9
  rcases h9 with ((h | h) | h) | h
  . omega
  . omega
  . exact Or.inl h
  . exact Or.inr h
 .
  intro a b ⟨x,hx,hx13⟩
  have hany : L.any (fun k => decide (13 <= k)) = true := List.any_eq_true.mpr ⟨x,hx,decide_eq_true hx13⟩
  simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h10
  rcases h10 with ((h | h) | h) | h
  . omega
  . omega
  . rw[h] at hany;simp at hany
  . exact h
 .
  intro a b ⟨x,hx,hx1,hx2⟩
  have hany : L.any (fun k => decide (6 <= k /\ k <= 12)) = true := List.any_eq_true.mpr ⟨x,hx,decide_eq_true ⟨hx1,hx2⟩⟩
  simp only[_bO,_bA,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h11
  rcases h11 with (((h | h) | h) | h) | h
  . omega
  . omega
  . rw[h] at hany;simp at hany
  . exact Or.inl h
  . exact Or.inr h
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h12
  rcases h12 with ((h | h) | h) | h
  . omega
  . omega
  . exact Or.inl h
  .
   right
   cases hLeq : L with
   | nil => simp [hLeq] at h
   | cons x1 L1 =>
    cases L1 with
    | nil => simp [hLeq] at h
    | cons x2 L2 =>
     cases L2 with
     | nil => simp [hLeq] at h
     | cons x3 L3 =>
      cases L3 with
      | nil => simp [hLeq] at h
      | cons x4 L4 =>
       cases L4 with
       | nil =>
        rw[hLeq] at h
        cases x1 with
        | zero => simp at h
        | succ x1 =>
         cases x1 with
         | zero => simp at h
         | succ x1 =>
          cases x1 with
          | zero => simp at h
          | succ x1 =>
           cases x1 with
           | succ _ => simp at h
           | zero =>
            cases x2 with
            | zero => simp at h
            | succ x2 =>
             cases x2 with
             | zero => simp at h
             | succ x2 =>
              cases x2 with
              | zero => simp at h
              | succ x2 =>
               cases x2 with
               | succ _ => simp at h
               | zero =>
                cases x3 with
                | zero => simp at h
                | succ x3 =>
                 cases x3 with
                 | zero => simp at h
                 | succ x3 =>
                  cases x3 with
                  | zero => simp at h
                  | succ x3 =>
                   cases x3 with
                   | zero => simp at h
                   | succ x3 =>
                    cases x3 with
                    | succ _ => simp at h
                    | zero =>
                     simp only[decide_eq_true_eq] at h
                     exact ⟨x4,h.1,h.2,rfl⟩
       | cons _ _ => simp [hLeq] at h
 .
  intro a b;simp only[Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h13
  rcases h13 with h | h <;> omega
 .
  intro a b x hx hx1 hx2
  have hany : L.any (fun k => decide (4 <= k /\ k <= 11)) = true := List.any_eq_true.mpr ⟨x,hx,decide_eq_true ⟨hx1,hx2⟩⟩
  simp only[Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h14
  rcases h14 with (h | h) | h <;> first | omega | (rw[h] at hany;simp at hany)
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h15
  rcases h15 with (((h | h) | h) | h) | h
  . omega
  . omega
  . exact Or.inl h
  . exact Or.inr (Or.inl h)
  . exact Or.inr (Or.inr h)
 .
  intro a b c;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h16
  rcases h16 with ((h | h) | h) | h
  . omega
  . omega
  . omega
  . exact h
 .
  intro a b c;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not] at h17
  rcases h17 with ((h | h) | h) | h
  . omega
  . omega
  . omega
  . exact h
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h18
  rcases h18 with (h | h) | h
  . omega
  . omega
  . exact h
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h19
  rcases h19 with ((((h | h) | h) | h) | h) | h
  . omega
  . omega
  . exact Or.inl h
  . exact Or.inr (Or.inl h)
  . exact Or.inr (Or.inr (Or.inl h))
  . exact Or.inr (Or.inr (Or.inr h))
 .
  intro a b;simp only[_bO,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,_bE] at h20
  rcases h20 with (h | h) | h
  . omega
  . omega
  . exact h
noncomputable def qC (rot : _P G) (d : G.Dart) : zO :=
 let L := q0 rot d.fst
 let r := _fz rot (rot d)
 let l := _fz rot (rot.symm d)
 if L = [3,11,13] then
  if qk rot d.fst then
   if r = 3 then .BL else .BR
  else
   if r = 3 then .AL else .AR
 else if L = [3,11,11] then
  if r = 3 then .CL else .CR
 else if L = [3,11,12] then
  if r = 3 then .D12L else .D12R
 else if L = [4,6,11] then
  if r = 4 then .D6L else .D6R
 else
  if r = 4 then .D2R
  else if l = 4 then .D2L
  else .D1
lemma qU (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  {d : G.Dart} (hdF : d ∈ q2 rot F)
  (hnoW : qZ (q0 rot d.fst) = false /\
      z0 (q0 rot d.fst) = false /\
      z4 (q0 rot d.fst) = false) :
  zd (qC rot d) = _fz rot (rot.symm d) /\
  za (qC rot d) = _fz rot (rot d) /\
  (zT (qC rot d) : ℚ) / 100000 <= cv rot d.fst * q5 rot d /\
  (qC rot d = .AL -> q0 rot d.fst = [3,11,13] /\ qk rot d.fst = false) /\
  (qC rot d = .AR -> q0 rot d.fst = [3,11,13] /\ qk rot d.fst = false) /\
  (qC rot d = .BL -> q0 rot d.fst = [3,11,13] /\ qk rot d.fst = true) /\
  (qC rot d = .BR -> q0 rot d.fst = [3,11,13] /\ qk rot d.fst = true) /\
  (qC rot d = .CL -> q0 rot d.fst = [3,11,11]) /\
  (qC rot d = .CR -> q0 rot d.fst = [3,11,11]) /\
  (qC rot d = .D12L -> q0 rot d.fst = [3,11,12]) /\
  (qC rot d = .D12R -> q0 rot d.fst = [3,11,12]) /\
  (qC rot d = .D6L -> q0 rot d.fst = [4,6,11]) /\
  (qC rot d = .D6R -> q0 rot d.fst = [4,6,11]) /\
  (qC rot d = .D1 -> q0 rot d.fst = [3,3,4,11] /\ _fz rot (rot (rot d)) = 4) /\
  (qC rot d = .D2L -> q0 rot d.fst = [3,3,4,11] /\ _fz rot (rot (rot d)) = 3) /\
  (qC rot d = .D2R -> q0 rot d.fst = [3,3,4,11] /\ _fz rot (rot (rot d)) = 3) := by
 have hd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
 have h11m : 11 ∈ q0 rot d.fst := (qu rot d.fst 11).mpr ⟨d,rfl,hd11⟩
 have ht := qE jp (qc d.fst)
 simp only[decide_eq_true h11m,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  List.all_cons,List.all_nil,Bool.and_true,_bA] at ht
 have hts : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 11
   if q0 rot d.fst == [3,11,11] then qp (q0 rot d.fst) w 84 279 100000
   else if q0 rot d.fst == [3,11,13] then
    if qk rot d.fst then qp (q0 rot d.fst) w 84 (-361) 100000
    else qp (q0 rot d.fst) w 84 (-121) 100000
   else if j5 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-200) 100000
   else false) = true := by
  have h1' : (let w : ℤ := qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 11
    if qZ (q0 rot d.fst) then qp (q0 rot d.fst) w 84 27 1000
    else if z0 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 15 1000
    else if z4 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 14 1000
    else if q0 rot d.fst == [3,11,11] then qp (q0 rot d.fst) w 84 279 100000
    else if q0 rot d.fst == [3,11,13] then
     if qk rot d.fst then qp (q0 rot d.fst) w 84 (-361) 100000
     else qp (q0 rot d.fst) w 84 (-121) 100000
    else if j5 (q0 rot d.fst) then qp (q0 rot d.fst) w 84 (-200) 100000
    else false) = true := by
   cases qk rot d.fst <;> cases qf rot d.fst <;>
    [exact ht.1.1;exact ht.1.2;exact ht.2.1;exact ht.2.2]
  simp only[hnoW.1,hnoW.2.1,hnoW.2.2,Bool.false_eq_true,↓reduceIte] at h1'
  exact h1'
 have hw_eq : cv rot d.fst * q5 rot d =
   (((qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 11 : ℤ) : ℚ) / (84 : ℤ)) *
    cv rot d.fst := by
  unfold q5 zk;rw[hd11];push_cast;ring
 have hcases : (q0 rot d.fst = [3,11,11] /\ (279 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) \/
   (q0 rot d.fst = [3,11,13] /\ qk rot d.fst = true /\
    -(361 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) \/
   (q0 rot d.fst = [3,11,13] /\ qk rot d.fst = false /\
    -(121 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) \/
   ((q0 rot d.fst = [3,11,12] \/ q0 rot d.fst = [4,6,11] \/ q0 rot d.fst = [3,3,4,11]) /\
    -(200 : ℚ) / 100000 <= cv rot d.fst * q5 rot d) := by
  split_ifs at hts with h1 h2 h3 h4
  .
   left;refine ⟨_bE.mp h1,?_⟩
   have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
  .
   right;left;refine ⟨_bE.mp h2,h3,?_⟩
   have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
  .
   right;right;left;refine ⟨_bE.mp h2,Bool.eq_false_iff.mpr h3,?_⟩
   have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
  .
   right;right;right
   have hD : q0 rot d.fst = [3,11,12] \/ q0 rot d.fst = [4,6,11] \/ q0 rot d.fst = [3,3,4,11] := by
    simpa[j5,or_assoc] using h4
   refine ⟨hD,?_⟩
   have hg := ql rot d.fst (qc d.fst) (by omega) (by omega) hts
   rw[hw_eq];norm_num at hg ⊢;exact hg
 rcases hcases with ⟨hL,hlb⟩ | ⟨hL,hb,hlb⟩ | ⟨hL,hb,hlb⟩ | ⟨hL | hL | hL,hlb⟩
 .
  have hr := qe rot q7 q1 hL
  have hpair : (_fz rot (rot d) = 3 /\ _fz rot (rot.symm d) = 11) \/
    (_fz rot (rot d) = 11 /\ _fz rot (rot.symm d) = 3) := by
   rcases hr with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
  rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   have hs : qC rot d = .CL := by unfold qC;simp [hL,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL];linarith
  .
   have hs : qC rot d = .CR := by unfold qC;simp [hL,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL];linarith
 .
  have hr := qe rot q7 q1 hL
  have hpair : (_fz rot (rot d) = 3 /\ _fz rot (rot.symm d) = 13) \/
    (_fz rot (rot d) = 13 /\ _fz rot (rot.symm d) = 3) := by
   rcases hr with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩ <;> omega
  rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   have hs : qC rot d = .BL := by unfold qC;simp [hL,hb,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL,hb];linarith
  .
   have hs : qC rot d = .BR := by unfold qC;simp [hL,hb,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL,hb];linarith
 .
  have hr := qe rot q7 q1 hL
  have hpair : (_fz rot (rot d) = 3 /\ _fz rot (rot.symm d) = 13) \/
    (_fz rot (rot d) = 13 /\ _fz rot (rot.symm d) = 3) := by
   rcases hr with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩ <;> omega
  rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   have hs : qC rot d = .AL := by unfold qC;simp [hL,hb,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL,hb];linarith
  .
   have hs : qC rot d = .AR := by unfold qC;simp [hL,hb,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL,hb];linarith
 .
  have hr := qe rot q7 q1 hL
  have hpair : (_fz rot (rot d) = 3 /\ _fz rot (rot.symm d) = 12) \/
    (_fz rot (rot d) = 12 /\ _fz rot (rot.symm d) = 3) := by
   rcases hr with ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩ <;> omega
  rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   have hs : qC rot d = .D12L := by unfold qC;simp [hL,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL];linarith
  .
   have hs : qC rot d = .D12R := by unfold qC;simp [hL,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL];linarith
 .
  have hr := qe rot q7 q1 hL
  have hpair : (_fz rot (rot d) = 4 /\ _fz rot (rot.symm d) = 6) \/
    (_fz rot (rot d) = 6 /\ _fz rot (rot.symm d) = 4) := by
   rcases hr with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ <;> omega
  rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   have hs : qC rot d = .D6L := by unfold qC;simp [hL,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL];linarith
  .
   have hs : qC rot d = .D6R := by unfold qC;simp [hL,h1]
   rw[hs];simp [zd,za,zT,h1,h2,hL];linarith
 ·
  have hdeg4 : (q0 rot d.fst).length = 4 := by rw[hL];rfl
  have hperm := (qi rot q1 hdeg4).2.2.2.2.2
  rw[hL,hd11] at hperm
  have hperm3 : [_fz rot (rot d),_fz rot (rot (rot d)),_fz rot (rot.symm d)].Perm [3,3,4] := by
   have h1 : [11,_fz rot (rot d),_fz rot (rot (rot d)),_fz rot (rot.symm d)].Perm
     [11,3,3,4] := hperm.trans (by decide)
   exact (List.perm_cons 11).mp h1
  have h3cases : (_fz rot (rot d) = 4 /\ _fz rot (rot (rot d)) = 3 /\ _fz rot (rot.symm d) = 3) \/
    (_fz rot (rot d) = 3 /\ _fz rot (rot (rot d)) = 4 /\ _fz rot (rot.symm d) = 3) \/
    (_fz rot (rot d) = 3 /\ _fz rot (rot (rot d)) = 3 /\ _fz rot (rot.symm d) = 4) := by
   rcases jm hperm3 with ⟨h1,⟨h2,h3⟩ | ⟨h2,h3⟩⟩ | ⟨h1,⟨h2,h3⟩ | ⟨h2,h3⟩⟩ | ⟨h1,⟨h2,h3⟩ | ⟨h2,h3⟩⟩
   . right;right;exact ⟨h1,h2,h3⟩
   . right;left;exact ⟨h1,h2,h3⟩
   . right;right;exact ⟨h1,h2,h3⟩
   . right;left;exact ⟨h1,h2,h3⟩
   . left;exact ⟨h1,h2,h3⟩
   . left;exact ⟨h1,h2,h3⟩
  rcases h3cases with ⟨hr4,hrr3,hl3⟩ | ⟨hr3,hrr4,hl3⟩ | ⟨hr3,hrr3,hl4⟩
  .
   have hs : qC rot d = .D2R := by unfold qC;simp [hL,hr4]
   rw[hs];simp [zd,za,zT,hr4,hrr3,hl3,hL];linarith
  .
   have hs : qC rot d = .D1 := by unfold qC;simp [hL,hr3,hl3]
   rw[hs];simp [zd,za,zT,hr3,hrr4,hl3,hL];linarith
  .
   have hs : qC rot d = .D2L := by unfold qC;simp [hL,hr3,hl4]
   rw[hs];simp [zd,za,zT,hr3,hrr3,hl4,hL];linarith
lemma yw (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d : G.Dart} (hdF : d ∈ q2 rot F)
  (h1 : qC rot d = .D1) (h2 : qC rot (_fs rot d) = .D1) : False := by
 have hd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
 have hfdF : _fs rot d ∈ q2 rot F := q9 rot F hdF
 have hs1 := qU rot q7 q1 qc hF11 hdF (hnoW d hdF)
 have hs2 := qU rot q7 q1 qc hF11 hfdF (hnoW _ hfdF)
 have hright1 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,h1];rfl
 have hleft1 : _fz rot (rot.symm d) = 3 := by rw[← hs1.1,h1];rfl
 have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1
 have hright2 : _fz rot (rot (_fs rot d)) = 3 := by rw[← hs2.2.1,h2];rfl
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2
 have hdeg4_1 : (q0 rot d.fst).length = 4 := by rw[hL1];rfl
 have hdeg4_2 : (q0 rot (_fs rot d).fst).length = 4 := by rw[hL2];rfl
 have htri := zZ rot hdF hright1
 set t := _fs rot (rot d)
 have ht3 : _fz rot t = 3 := htri.1
 have hopp : qM rot t = F := htri.2.1
 have hts_sz : _fz rot (rot.symm t) = 4 := by rw[htri.2.2.2.2.2.1,hrr1]
 have htr_sz : _fz rot (rot t) = 4 := by
  rw[htri.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_2).2.1,hrr2]
 have hc3 : 1 <= (q0 rot t.fst).count 3 := qb rot rfl ht3
 have hc4 : 2 <= (q0 rot t.fst).count 4 := qt rot q7 q1 t htr_sz hts_sz
 rcases (qI (qc t.fst)).1.2.2.2.2.2.2.2.2.1 hc3 hc4 with hTS | h3445
 . exact hnoSp t.fst (zn rot hF11 hTS ht3 hopp)
 .
  have hdeg4_t : (q0 rot t.fst).length = 4 := by rw[h3445];rfl
  have htp := qi rot q1 hdeg4_t
  have hp5 : _fz rot (rot (rot t)) = 5 := by
   have hp := htp.2.2.2.2.2
   rw[h3445,ht3,htr_sz,hts_sz] at hp
   have h1' : [3,4,_fz rot (rot (rot t)),4].Perm [3,4,5,4] := hp.trans (by decide)
   have h2' := (List.perm_cons 3).mp h1'
   have h3' := (List.perm_cons 4).mp h2'
   rcases wn h3' with ⟨h,_⟩ | ⟨_,h⟩ <;> omega
  have hnotA1 : zb (q0 rot (rot (rot t)).snd) = false := by
   cases hA : zb (q0 rot (rot (rot t)).snd);· rfl
   exfalso
   obtain ⟨a,ha14,ha19,hLa⟩ := wK.mp hA
   set q₀ := rot.symm t
   have hq0_sz : _fz rot q₀ = 4 := hts_sz
   have hq1_eq : _fs rot q₀ = rot (rot d) := by
    change rot q₀.symm = _;dsimp only[q₀];rw[htri.2.2.2.1,SimpleGraph.Dart.symm_symm]
   set q₁ := _fs rot q₀
   set q₂ := _fs rot q₁
   set q₃ := _fs rot q₂
   have hfq3 : _fs rot q₃ = q₀ := by
    have hcyc := qq rot q₀;rw[hq0_sz] at hcyc
    simpa[q₁,q₂,q₃,Function.iterate_succ_apply'] using hcyc
   have hq3_eq : q₃ = (rot (rot t)).symm := by
    have h1' : rot q₃.symm = q₀ := hfq3
    have h2' : q₃.symm = rot.symm (rot.symm t) := by
     calc
      q₃.symm = rot.symm (rot q₃.symm) := (qD rot _).symm
      _ = rot.symm (rot.symm t) := congrArg rot.symm h1'
    rw[htp.2.1] at h2'
    rw[← SimpleGraph.Dart.symm_symm q₃,h2']
   have hq3_fst : q₃.fst = (rot (rot t)).snd := by rw[hq3_eq];rfl
   have hq3_4 : _fz rot q₃ = 4 := by rw[qo,qo,qo,hq0_sz]
   have hq3_r5 : _fz rot (rot q₃) = 5 := by rw[qh,hq3_eq,SimpleGraph.Dart.symm_symm,hp5]
   have hq3_la : _fz rot (rot.symm q₃) = a := by
    rw[← hq3_fst] at hLa
    have hr := qe rot q7 q1 hLa
    rcases hr with ⟨_,⟨h1',h2'⟩ | ⟨h1',h2'⟩⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
   have hq2_4 : _fz rot q₂ = 4 := by rw[qo,qo,hq0_sz]
   have hq2_ra : _fz rot (rot q₂) = a := by rw[← q8];exact hq3_la
   have hq2_l3 : _fz rot (rot.symm q₂) = 3 := by
    rw[q8,hq1_eq,(qi rot q1 hdeg4_1).1,hleft1]
   have hq2_deg3 : (q0 rot q₂.fst).length = 3 := by
    have h3m := qb rot (qg rot q1 q₂) hq2_l3
    have h4m := qb rot rfl hq2_4
    have ham : ∃ x ∈ q0 rot q₂.fst,13 <= x := ⟨a,(qu rot _ _).mpr ⟨rot q₂,qx rot q1 q₂,hq2_ra⟩,by omega⟩
    exact (qI (qc q₂.fst)).1.2.2.2.2.2.2.2.2.2.1 h3m h4m ham
   set u₂ := rot ((_fs rot).symm d)
   have hu2_3 : _fz rot u₂ = 3 := by rw[qw,hleft1]
   have hfu2 : _fs rot u₂ = q₁.symm := by
    have hcyc := qq rot q₁.symm
    have hq1s_3 : _fz rot q₁.symm = 3 := by
     rw[← qh,hq1_eq,(qi rot q1 hdeg4_1).1,hleft1]
    have hfq1s : _fs rot q₁.symm = rot.symm d := by
     change rot q₁.symm.symm = _;rw[SimpleGraph.Dart.symm_symm,hq1_eq,(qi rot q1 hdeg4_1).1]
    have hfu1 : _fs rot (rot.symm d) = u₂ := by
     rw[← zh rot d]
     change rot ((_fs rot).symm d).symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    rw[hq1s_3,Function.iterate_succ_apply,hfq1s,Function.iterate_succ_apply,hfu1] at hcyc
    simpa using hcyc
   have hu2_ra : _fz rot (rot u₂) = a := by
    have hu2s : u₂.symm = rot q₂ := by
     have h1' : rot u₂.symm = rot.symm q₂ := by rw[qz];exact hfu2
     have h2' : u₂.symm = rot.symm (rot.symm q₂) := by
      calc
       u₂.symm = rot.symm (rot u₂.symm) := (qD rot _).symm
       _ = rot.symm (rot.symm q₂) := congrArg rot.symm h1'
     rw[qG rot q1 hq2_deg3] at h2';exact h2'
    rw[qh,hu2s,hq2_ra]
   set w₁ := (_fs rot).symm d
   have hw1_11 : _fz rot w₁ = 11 := by
    have := qo rot w₁;rw[qs] at this;rw[← this,hd11]
   exact (qI (qc w₁.fst)).1.2.2.2.2.1
    (qb rot (qx rot q1 w₁) hu2_3)
    (qb rot rfl hw1_11)
    a ((qu rot _ _).mpr ⟨rot u₂,by rw[qx rot q1,qx rot q1],hu2_ra⟩) ha14 ha19
  have hnotA2 : zb (q0 rot (rot t).snd) = false := by
   cases hA : zb (q0 rot (rot t).snd);· rfl
   exfalso
   obtain ⟨a,ha14,ha19,hLa⟩ := wK.mp hA
   set r₀ := rot t
   have hr0_sz : _fz rot r₀ = 4 := htr_sz
   set r₁ := _fs rot r₀
   set r₂ := _fs rot r₁
   set r₃ := _fs rot r₂
   have hr1_fst : r₁.fst = (rot t).snd := qS rot q1 r₀
   have hr1_4 : _fz rot r₁ = 4 := by rw[qo,hr0_sz]
   have hr1_l5 : _fz rot (rot.symm r₁) = 5 := by rw[q8,hp5]
   have hr1_ra : _fz rot (rot r₁) = a := by
    rw[← hr1_fst] at hLa
    have hr := qe rot q7 q1 hLa
    rcases hr with ⟨_,⟨h1',h2'⟩ | ⟨h1',h2'⟩⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
   have hfr3 : _fs rot r₃ = r₀ := by
    have hcyc := qq rot r₀;rw[hr0_sz] at hcyc
    simpa[r₁,r₂,r₃,Function.iterate_succ_apply'] using hcyc
   have hr3_eq : r₃ = t.symm := by
    have h1' : _fs rot t.symm = r₀ := by change rot t.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    exact (_fs rot).injective (hfr3.trans h1'.symm)
   have hr2_4 : _fz rot r₂ = 4 := by rw[qo,hr1_4]
   have hr2_la : _fz rot (rot.symm r₂) = a := by rw[q8,hr1_ra]
   have hr2_r3 : _fz rot (rot r₂) = 3 := by
    rw[← q8,show _fs rot r₂ = r₃ from rfl,hr3_eq,htri.2.2.2.2.2.2.1]
    have h4' : rot.symm (rot.symm (rot.symm (_fs rot d))) = rot (_fs rot d) := by
     rw[(qi rot q1 hdeg4_2).2.1,qD]
    rw[h4',hright2]
   have hr2_deg3 : (q0 rot r₂.fst).length = 3 := by
    have h3m := qb rot (qx rot q1 r₂) hr2_r3
    have h4m := qb rot rfl hr2_4
    have ham : ∃ x ∈ q0 rot r₂.fst,13 <= x := ⟨a,(qu rot _ _).mpr ⟨rot.symm r₂,qg rot q1 r₂,hr2_la⟩,by omega⟩
    exact (qI (qc r₂.fst)).1.2.2.2.2.2.2.2.2.2.1 h3m h4m ham
   set w₆ := _fs rot (_fs rot d)
   have hfu1' : _fs rot (rot r₂) = (_fs rot d).symm := by
    have hcyc := qq rot (rot (_fs rot d))
    have hsz3 : _fz rot (rot (_fs rot d)) = 3 := hright2
    have hu0 : rot (_fs rot d) = r₂.symm := by
     have h1' : rot.symm r₃ = r₂.symm := qz rot r₂
     rw[hr3_eq,htri.2.2.2.2.2.2.1,(qi rot q1 hdeg4_2).2.1,qD] at h1'
     exact h1'
    have hfu0 : _fs rot (rot (_fs rot d)) = rot r₂ := by
     rw[hu0];change rot r₂.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    have hff : _fs rot (_fs rot (rot r₂)) = rot (_fs rot d) := by
     rw[hsz3,Function.iterate_succ_apply,hfu0] at hcyc;simpa using hcyc
    have hf_eq : _fs rot (_fs rot d).symm = rot (_fs rot d) := by
     change rot (_fs rot d).symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    exact (_fs rot).injective (hff.trans hf_eq.symm)
   have hw6_11 : _fz rot w₆ = 11 := by rw[qo,qo,hd11]
   have hw6_l3 : _fz rot (rot.symm w₆) = 3 := by rw[q8,hright2]
   have hw6_lla : _fz rot (rot.symm (rot.symm w₆)) = a := by
    have h1' : rot.symm w₆ = _fs rot (rot r₂) := by rw[qz,hfu1']
    rw[h1',qz,← qh,
     qH rot q1 hr2_deg3,hr2_la]
   exact (qI (qc w₆.fst)).1.2.2.2.2.1
    (qb rot (qg rot q1 w₆) hw6_l3)
    (qb rot rfl hw6_11)
    a ((qu rot _ _).mpr ⟨rot.symm (rot.symm w₆),by rw[qg rot q1,qg rot q1],hw6_lla⟩) ha14 ha19
  exact hnoSp t.fst (jx rot q1 hF11 h3445 ht3 hp5 hopp hnotA1 hnotA2)
lemma yh (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d : G.Dart} (hdF : d ∈ q2 rot F)
  (h1 : qC rot d = .D2L) (h2 : qC rot (_fs rot d) = .D2R) : False := by
 have hfdF : _fs rot d ∈ q2 rot F := q9 rot F hdF
 have hs1 := qU rot q7 q1 qc hF11 hdF (hnoW d hdF)
 have hs2 := qU rot q7 q1 qc hF11 hfdF (hnoW _ hfdF)
 have hright1 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,h1];rfl
 have hleft1 : _fz rot (rot.symm d) = 4 := by rw[← hs1.1,h1];rfl
 have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1
 have hright2 : _fz rot (rot (_fs rot d)) = 4 := by rw[← hs2.2.1,h2];rfl
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2
 have hdeg4_1 : (q0 rot d.fst).length = 4 := by rw[hL1];rfl
 have hdeg4_2 : (q0 rot (_fs rot d).fst).length = 4 := by rw[hL2];rfl
 have htri := zZ rot hdF hright1
 set t := _fs rot (rot d)
 have ht3 : _fz rot t = 3 := htri.1
 have hopp : qM rot t = F := htri.2.1
 have hts_3 : _fz rot (rot.symm t) = 3 := by rw[htri.2.2.2.2.2.1,hrr1]
 have htr_3 : _fz rot (rot t) = 3 := by
  rw[htri.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_2).2.1,hrr2]
 have hc3 : 3 <= (q0 rot t.fst).count 3 := y8 rot rfl (qx rot q1 t)
  (qg rot q1 t) (zj rot q7 q1 t).symm (z2 rot q7 q1 t).symm
  (zy rot q7 q1 t) ht3 htr_3 hts_3
 have h3s := qE jg (qc t.fst)
 simp only[decide_eq_true hc3,Bool.not_true,Bool.false_eq_true,↓reduceIte,_bO,_bE] at h3s
 set u₀ := rot.symm t
 have hu1_eq : _fs rot u₀ = rot (rot d) := by
  change rot u₀.symm = _;dsimp only[u₀];rw[htri.2.2.2.1,SimpleGraph.Dart.symm_symm]
 set u₁ := _fs rot u₀
 set u₂ := _fs rot u₁
 have hfu2 : _fs rot u₂ = u₀ := by
  have hcyc := qq rot u₀;rw[hts_3] at hcyc
  simpa[u₁,u₂,Function.iterate_succ_apply'] using hcyc
 have hu2_3 : _fz rot u₂ = 3 := by rw[qo,qo,hts_3]
 have hu2_l4 : _fz rot (rot.symm u₂) = 4 := by
  rw[q8,hu1_eq,(qi rot q1 hdeg4_1).1,hleft1]
 have hu2s : u₂.symm = rot.symm (rot.symm t) := by
  have h1' : rot u₂.symm = rot.symm t := hfu2
  calc
   u₂.symm = rot.symm (rot u₂.symm) := (qD rot _).symm
   _ = rot.symm (rot.symm t) := congrArg rot.symm h1'
 have hflank1 : qP rot (rot.symm u₂) u₂ = F := by
  unfold qP;rw[if_pos (qs rot u₂)]
  have hfq : _fs rot (rot.symm u₂) = rot.symm d := by
   rw[qz];change rot u₁.symm.symm = _
   rw[SimpleGraph.Dart.symm_symm,hu1_eq,(qi rot q1 hdeg4_1).1]
  rw[hfq,← zh rot d,SimpleGraph.Dart.symm_symm,
   wT,(q3 rot F d).mp hdF]
 rcases h3s with (hTS | h33335) | h333a
 . exact hnoSp t.fst (zn rot hF11 hTS ht3 hopp)
 .
  have hp5_ex : ∃ p ∈ qd G t.fst,_fz rot p = 5 := by
   have h5m : 5 ∈ q0 rot t.fst := by rw[h33335];simp
   obtain ⟨p,hpf,hp5⟩ := (qu rot t.fst 5).mp h5m
   exact ⟨p,(q6 _ _).mpr hpf,hp5⟩
  obtain ⟨p,hp_mem,hp5⟩ := hp5_ex
  have hp_fst : p.fst = t.fst := (q6 _ _).mp hp_mem
  have hd5 : Nat.card (G.neighborSet t.fst) = 5 := by rw[← zq,h33335];rfl
  obtain ⟨k,hk5,hkp⟩ := zR rot q1 hp_fst
  rw[hd5] at hk5
  have hk23 : k = 2 \/ k = 3 := by
   rcases (show k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
   . simp at hkp;rw[← hkp] at hp5;omega
   . simp at hkp;rw[← hkp] at hp5;omega
   . left;rfl
   . right;rfl
   .
    exfalso
    have h4 : rot^[4] t = rot.symm t := by
     have hcyc := zx rot q1 t;rw[hd5] at hcyc
     calc
      rot^[4] t = rot.symm (rot (rot^[4] t)) := (qD rot _).symm
      _ = rot.symm (rot^[5] t) := by rw[← Function.iterate_succ_apply' (⇑rot) 4 t]
      _ = rot.symm t := congrArg rot.symm hcyc
    rw[h4] at hkp;rw[← hkp] at hp5;omega
  unfold qj at hnoSp
  specialize hnoSp t.fst
  rw[if_neg (by simp [qL,h33335]),h33335] at hnoSp
  dsimp only[w0] at hnoSp
  rw[if_pos ⟨rfl,rfl,rfl,rfl,rfl⟩] at hnoSp
  apply hnoSp
  refine _mB.mpr ⟨p,_mF.mpr ⟨hp_mem,hp5⟩,?_⟩
  rcases hk23 with rfl | rfl
  .
   have hr3p : rot (rot (rot p)) = t := by
    have hcyc := zx rot q1 t;rw[hd5] at hcyc
    simpa[← hkp,Function.iterate_succ_apply'] using hcyc
   have hsp_eq : rot.symm p = rot t := by rw[← hkp];simp [Function.iterate_succ_apply']
   set v₀ := rot t
   set v₁ := _fs rot v₀
   have hv1_fst : v₁.fst = (rot.symm p).snd := by rw[hsp_eq];exact qS rot q1 v₀
   have hv1_3 : _fz rot v₁ = 3 := by rw[qo,htr_3]
   have hv1_l5 : _fz rot (rot.symm v₁) = 5 := by
    rw[q8];simpa[v₀,← hkp] using hp5
   have hfv1 : _fs rot v₁ = t.symm := by
    have hcyc := qq rot t.symm
    have hts3 : _fz rot t.symm = 3 := by rw[← qh,htr_3]
    have hfts : _fs rot t.symm = v₀ := by change rot t.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    rw[hts3,Function.iterate_succ_apply,hfts] at hcyc;simpa[v₁] using hcyc
   have hv1_r4 : _fz rot (rot v₁) = 4 := by
    have hv1s : v₁.symm = rot (_fs rot d) := by
     have h1' : rot v₁.symm = t.symm := hfv1
     calc
      v₁.symm = rot.symm (rot v₁.symm) := (qD rot _).symm
      _ = rot.symm (rot.symm (rot.symm (_fs rot d))) := by rw[h1',htri.2.2.2.2.2.2.1]
      _ = rot (_fs rot d) := by rw[(qi rot q1 hdeg4_2).2.1,qD]
    rw[qh,hv1s,hright2]
   have hA : zp (q0 rot (rot.symm p).snd) = true := by
    rw[← hv1_fst]
    exact (qI (qc v₁.fst)).2.2.2.2.2.2.1
     (qb rot rfl hv1_3)
     (qb rot (qx rot q1 v₁) hv1_r4)
     (qb rot (qg rot q1 v₁) hv1_l5)
   apply Finset.mem_union_right
   have hcond : ((zp (q0 rot (rot.symm p).snd) &&
     (q4 rot (qM rot (rot (rot (rot p)))) == 11)) ||
     (q4 rot (qM rot (rot (rot (rot p)))) == 40) ||
     (q4 rot (qM rot (rot (rot (rot p)))) == 41)) = true := by
    rw[hr3p,hopp,hF11,hA];decide
   rw[if_pos hcond,hr3p,hopp];simp
  .
   have hr2p : rot (rot p) = t := by
    have hcyc := zx rot q1 t;rw[hd5] at hcyc
    simpa[← hkp,Function.iterate_succ_apply'] using hcyc
   have hrrs_p : rot.symm (rot.symm t) = p := by
    calc
     rot.symm (rot.symm t) = rot.symm (rot.symm (rot (rot p))) := by rw[hr2p]
     _ = p := by rw[qD,qD]
   have hu2_fst : u₂.fst = p.snd := by
    have := congrArg (fun z : G.Dart => z.snd) hu2s;simpa[hrrs_p] using this
   have hu2_r5 : _fz rot (rot u₂) = 5 := by rw[qh,hu2s,hrrs_p,hp5]
   have hA : zp (q0 rot p.snd) = true := by
    rw[← hu2_fst]
    exact (qI (qc u₂.fst)).2.2.2.2.2.2.1
     (qb rot rfl hu2_3)
     (qb rot (qg rot q1 u₂) hu2_l4)
     (qb rot (qx rot q1 u₂) hu2_r5)
   apply Finset.mem_union_left
   have hcond : ((zp (q0 rot p.snd) &&
     (q4 rot (qM rot (rot (rot p))) == 11)) ||
     (q4 rot (qM rot (rot (rot p))) == 40) ||
     (q4 rot (qM rot (rot (rot p))) == 41)) = true := by
    rw[hr2p,hopp,hF11,hA];decide
   rw[if_pos hcond,hr2p,hopp];simp
 .
  have hL333a : ∃ a,5 <= a /\ q0 rot t.fst = [3,3,3,a] := by
   cases hLt : q0 rot t.fst with
   | nil => simp [hLt] at h333a
   | cons x1 L1 =>
    cases L1 with
    | nil => simp [hLt] at h333a
    | cons x2 L2 =>
     cases L2 with
     | nil => simp [hLt] at h333a
     | cons x3 L3 =>
      cases L3 with
      | nil => simp [hLt] at h333a
      | cons a L4 =>
       cases L4 with
       | nil =>
        rw[hLt] at h333a
        have hx1 : x1 = 3 := by by_contra hne;match x1,hne,h333a with | 3,hne,_ => exact hne rfl
        subst hx1
        have hx2 : x2 = 3 := by by_contra hne;match x2,hne,h333a with | 3,hne,_ => exact hne rfl
        subst hx2
        have hx3 : x3 = 3 := by by_contra hne;match x3,hne,h333a with | 3,hne,_ => exact hne rfl
        subst hx3
        exact ⟨a,of_decide_eq_true h333a,rfl⟩
       | cons _ _ => simp [hLt] at h333a
  obtain ⟨a,ha5,hL_t⟩ := hL333a
  have hdeg4_t : (q0 rot t.fst).length = 4 := by rw[hL_t];rfl
  have htp := qi rot q1 hdeg4_t
  have ha_opp : _fz rot (rot (rot t)) = a := by
   have hp := htp.2.2.2.2.2
   rw[hL_t,ht3,htr_3,hts_3] at hp
   have hs := hp.sum_eq;simp at hs;omega
  by_cases ha10 : a <= 10
  . exact hnoSp t.fst (jw rot q1 hF11 hL_t ha5 ha10 ha_opp hopp)
  .
   by_cases ha12 : a <= 12
   .
    have h1112 : q0 rot t.fst = [3,3,3,11] \/ q0 rot t.fst = [3,3,3,12] := by
     rcases (show a = 11 \/ a = 12 by omega) with rfl | rfl <;> [exact Or.inl hL_t;exact Or.inr hL_t]
    exact hnoSp t.fst (zw rot hF11 (Or.inr (Or.inr h1112)) ht3 hopp)
   .
    have hu2_ra : _fz rot (rot u₂) = a := by rw[qh,hu2s,htp.2.1,ha_opp]
    have ha41 : a <= 41 := by
     have hp := qE wq (qc t.fst)
     simp only[_bA,decide_eq_true_eq,List.all_eq_true] at hp
     exact (hp.1.2 a (by rw[hL_t];simp)).2
    have hlen3 : (q0 rot u₂.fst).length = 3 := (qI (qc u₂.fst)).1.2.2.2.2.2.2.2.2.2.1
     (qb rot rfl hu2_3)
     (qb rot (qg rot q1 u₂) hu2_l4)
     ⟨a,(qu rot _ _).mpr ⟨rot u₂,qx rot q1 u₂,hu2_ra⟩,by omega⟩
    have hLu2 : q0 rot u₂.fst = [3,4,a] := by
     have hsub : ({u₂,rot u₂,rot.symm u₂} : Finset G.Dart) ⊆ qd G u₂.fst := by
      intro z hz;simp only[_mN,_mS] at hz
      rcases hz with rfl | rfl | rfl
      . exact (q6 _ _).mpr rfl
      . exact (q6 _ _).mpr (qx rot q1 u₂)
      . exact (q6 _ _).mpr (qg rot q1 u₂)
     have hc3' : ({u₂,rot u₂,rot.symm u₂} : Finset G.Dart).card = 3 := by
      rw[Finset.card_insert_of_notMem (by simp [(zj rot q7 q1 u₂).symm,(z2 rot q7 q1 u₂).symm]),
       Finset.card_pair (zy rot q7 q1 u₂)]
     have heq : qd G u₂.fst = {u₂,rot u₂,rot.symm u₂} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw[wu,← zq,hlen3,hc3'])).symm
     have hperm : [3,a,4].Perm (q0 rot u₂.fst) := by
      have hsort : ((q0 rot u₂.fst : Multiset ℕ)) = (qd G u₂.fst).val.map (_fz rot) :=
       Multiset.sort_eq _ _
      rw[← Multiset.coe_eq_coe,hsort,heq]
      simp [(zj rot q7 q1 u₂).symm,(z2 rot q7 q1 u₂).symm,
       zy rot q7 q1 u₂,hu2_3,hu2_ra,hu2_l4];rfl
     exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (j0 rot u₂.fst) (by simp;omega) (hperm.symm.trans (List.Perm.cons 3 (List.Perm.swap 4 a [])))
    have hq_fst : (rot.symm u₂).fst = u₂.fst := qg rot q1 u₂
    exact hnoSp (rot.symm u₂).fst (w3 rot hF11 (by rw[hq_fst];exact hLu2)
     (by omega) ha41 hu2_l4 hu2_3 hq_fst.symm hflank1)
lemma yl (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d : G.Dart} (hdF : d ∈ q2 rot F) :
  wP (qC rot d) (qC rot (_fs rot d)) = true := by
 set e := _fs rot d
 have heF : e ∈ q2 rot F := q9 rot F hdF
 have hs1 := qU rot q7 q1 qc hF11 hdF (hnoW d hdF)
 have hs2 := qU rot q7 q1 qc hF11 heF (hnoW e heF)
 have hmatch : za (qC rot d) = zd (qC rot e) := by
  rw[hs1.2.1,hs2.1,q8]
 have hhd11 : _fz rot d = 11 := by rw[← qa,(q3 rot F d).mp hdF,hF11]
 have hbeta_eq_on_13 : _fz rot (rot d) = 13 -> q0 rot d.fst = [3,11,13] ->
   q0 rot e.fst = [3,11,13] -> qk rot d.fst = qk rot e.fst := by
  intro hr13 hL1 hL2
  have hds13 : _fz rot d.symm = 13 := by rw[← qh,hr13]
  have hds_r11 : _fz rot (rot d.symm) = 11 := by rw[qh,SimpleGraph.Dart.symm_symm,hhd11]
  have hds_fst : d.symm.fst = e.fst := (qS rot q1 d).symm
  have hfds_fst : (_fs rot d.symm).fst = d.fst := by
   rw[qS rot q1];rfl
  have hiff := w1 rot q7 q1 hds13 hds_r11 (by rw[hds_fst];exact hL2) (by rw[hfds_fst];exact hL1)
  rw[hds_fst,hfds_fst] at hiff
  cases hb1 : qk rot d.fst <;> cases hb2 : qk rot e.fst
  . rfl
  . exfalso;have := hiff.2.mpr (hiff.1.mp hb2);rw[hb1] at this;simp at this
  . exfalso;have := hiff.1.mpr (hiff.2.mp hb1);rw[hb2] at this;simp at this
  . rfl
 have hapex_sz : _fz rot (rot d) = 3 ->
   let t := _fs rot (rot d)
   _fz rot t = 3 /\ qM rot t = F /\
   _fz rot (rot.symm t) = _fz rot (rot (rot d)) /\
   _fz rot (rot t) = _fz rot (rot.symm (rot.symm e)) := fun h3 => by
  have ht := zZ rot hdF h3
  exact ⟨ht.1,ht.2.1,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2.2.2⟩
 unfold wP
 rw[show (za (qC rot d) != zd (qC rot e)) = false by simp [hmatch]]
 simp only[Bool.false_eq_true,↓reduceIte]
 cases ha : qC rot d <;> cases hb : qC rot e <;>
  (try simp [ha,hb,za,zd] at hmatch) <;> (try rfl)
 ·
  have ⟨hL1,_⟩ := hs1.2.2.2.1 ha;have ⟨hL2,_⟩ := hs2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h13_1 : _fz rot (rot (rot d)) = 13 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h13_2 : _fz rot (rot.symm (rot.symm e)) = 13 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,_,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  exact False.elim ((qI (qc t.fst)).1.2.2.2.1
   (qb rot rfl ht3)
   (qt rot q7 q1 t (hsR.trans h13_2) (hsL.trans h13_1)))
 ·
  have ⟨hL2,hb2⟩ := hs2.2.2.2.2.2.2.1 hb
  rcases zf rot q7 q1 qc hF11 heF hL2 hb2 with ⟨h3,_,_⟩ | ⟨_,hLC,_⟩
  .
   have : _fz rot (rot e) = 13 := by rw[← hs2.2.1,hb];rfl
   omega
  .
   have hprev : (_fs rot).symm e = d := qD (_fs rot) d
   rw[hprev] at hLC
   have ⟨hL1,_⟩ := hs1.2.2.2.1 ha;rw[hL1] at hLC;simp at hLC
 ·
  have ⟨hL1,_⟩ := hs1.2.2.2.1 ha;have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h13_1 : _fz rot (rot (rot d)) = 13 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h4_2 : _fz rot (rot.symm (rot.symm e)) = 4 := by
   rw[(qi rot q1 (by rw[hL2];rfl)).2.1,hrr2]
  have ⟨ht3,hopp,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  have hLt := (qI (qc t.fst)).1.2.2.2.2.2.2.2.1
   (qb rot rfl ht3)
   (qb rot (qx rot q1 t) (hsR.trans h4_2))
   (qb rot (qg rot q1 t) (hsL.trans h13_1))
  exact False.elim (hnoSp t.fst (wf rot hF11 hLt (by omega) (by omega) ht3 hopp))
 ·
  have ⟨hL1,_⟩ := hs1.2.2.2.1 ha;have hL2 := hs2.2.2.2.2.2.2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h13_1 : _fz rot (rot (rot d)) = 13 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h12_2 : _fz rot (rot.symm (rot.symm e)) = 12 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,_,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  exact False.elim ((qI (qc t.fst)).1.2.2.1
   (qb rot rfl ht3)
   (qb rot (qx rot q1 t) (hsR.trans h12_2))
   (qb rot (qg rot q1 t) (hsL.trans h13_1)))
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.1 ha;have ⟨hL2,hb2⟩ := hs2.2.2.2.2.2.1 hb
  have hr13 : _fz rot (rot d) = 13 := by rw[← hs1.2.1,ha];rfl
  have heq := hbeta_eq_on_13 hr13 hL1 hL2;rw[hb1,hb2] at heq;simp at heq
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.2.1 ha
  rcases zf rot q7 q1 qc hF11 hdF hL1 hb1 with ⟨_,hLC,_⟩ | ⟨h3,_,_⟩
  . have ⟨hL2,_⟩ := hs2.2.2.2.2.1 hb;rw[hL2] at hLC;simp at hLC
  .
   have : _fz rot (rot.symm d) = 13 := by rw[← hs1.1,ha];rfl
   omega
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.2.1 ha
  rcases zf rot q7 q1 qc hF11 hdF hL1 hb1 with ⟨_,hLC,_⟩ | ⟨h3,_,_⟩
  . have ⟨hL2,_⟩ := hs2.2.2.2.2.2.2.1 hb;rw[hL2] at hLC;simp at hLC
  .
   have : _fz rot (rot.symm d) = 13 := by rw[← hs1.1,ha];rfl
   omega
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.2.1 ha
  rcases zf rot q7 q1 qc hF11 hdF hL1 hb1 with ⟨_,hLC,_⟩ | ⟨h3,_,_⟩
  . have ⟨hL2,_⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb;rw[hL2] at hLC;simp at hLC
  .
   have : _fz rot (rot.symm d) = 13 := by rw[← hs1.1,ha];rfl
   omega
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.2.1 ha
  rcases zf rot q7 q1 qc hF11 hdF hL1 hb1 with ⟨_,hLC,_⟩ | ⟨h3,_,_⟩
  . have ⟨hL2,_⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hb;rw[hL2] at hLC;simp at hLC
  .
   have : _fz rot (rot.symm d) = 13 := by rw[← hs1.1,ha];rfl
   omega
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.2.1 ha
  rcases zf rot q7 q1 qc hF11 hdF hL1 hb1 with ⟨_,hLC,_⟩ | ⟨h3,_,_⟩
  . have hL2 := hs2.2.2.2.2.2.2.2.2.2.2.1 hb;rw[hL2] at hLC;simp at hLC
  .
   have : _fz rot (rot.symm d) = 13 := by rw[← hs1.1,ha];rfl
   omega
 ·
  have ⟨hL1,hb1⟩ := hs1.2.2.2.2.2.2.1 ha;have ⟨hL2,hb2⟩ := hs2.2.2.2.1 hb
  have hr13 : _fz rot (rot d) = 13 := by rw[← hs1.2.1,ha];rfl
  have heq := hbeta_eq_on_13 hr13 hL1 hL2;rw[hb1,hb2] at heq;simp at heq
 ·
  have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha;have ⟨hL2,_⟩ := hs2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h13_2 : _fz rot (rot.symm (rot.symm e)) = 13 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,hopp,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  have hLt := (qI (qc t.fst)).1.2.2.2.2.2.2.2.1
   (qb rot rfl ht3)
   (qb rot (qg rot q1 t) (hsL.trans hrr1))
   (qb rot (qx rot q1 t) (hsR.trans h13_2))
  exact False.elim (hnoSp t.fst (wf rot hF11 hLt (by omega) (by omega) ht3 hopp))
 ·
  have ⟨hL2,hb2⟩ := hs2.2.2.2.2.2.2.1 hb
  rcases zf rot q7 q1 qc hF11 heF hL2 hb2 with ⟨h3,_,_⟩ | ⟨_,hLC,_⟩
  .
   have : _fz rot (rot e) = 13 := by rw[← hs2.2.1,hb];rfl
   omega
  .
   have hprev : (_fs rot).symm e = d := qD (_fs rot) d
   rw[hprev] at hLC
   have ⟨hL1,_⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha;rw[hL1] at hLC;simp at hLC
 ·
  exact False.elim (yw rot q7 q1 qc hF11 hnoSp hnoW hdF ha hb)
 ·
  have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha;have hL2 := hs2.2.2.2.2.2.2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h12_2 : _fz rot (rot.symm (rot.symm e)) = 12 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,hopp,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  have hLt := (qI (qc t.fst)).1.2.2.2.2.2.1
   (qb rot rfl ht3)
   (qb rot (qg rot q1 t) (hsL.trans hrr1))
   (qb rot (qx rot q1 t) (hsR.trans h12_2))
  exact False.elim (hnoSp t.fst (wf rot hF11 hLt (by omega) (by omega) ht3 hopp))
 ·
  have ⟨hL2,hb2⟩ := hs2.2.2.2.2.2.2.1 hb
  rcases zf rot q7 q1 qc hF11 heF hL2 hb2 with ⟨h3,_,_⟩ | ⟨_,hLC,_⟩
  .
   have : _fz rot (rot e) = 13 := by rw[← hs2.2.1,hb];rfl
   omega
  .
   have hprev : (_fs rot).symm e = d := qD (_fs rot) d
   rw[hprev] at hLC
   have ⟨hL1,_⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha;rw[hL1] at hLC;simp at hLC
 ·
  exact False.elim (yh rot q7 q1 qc hF11 hnoSp hnoW hdF ha hb)
 ·
  have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha;have hL2 := hs2.2.2.2.2.2.2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h12_2 : _fz rot (rot.symm (rot.symm e)) = 12 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,hopp,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  have hLt := (qI (qc t.fst)).1.2.2.2.2.2.2.1
   (qX rot rfl (qg rot q1 t) (z2 rot q7 q1 t).symm ht3 (hsL.trans hrr1))
   (qb rot (qx rot q1 t) (hsR.trans h12_2))
  exact False.elim (hnoSp t.fst (zw rot hF11
   (hLt.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))) ht3 hopp))
 ·
  have hL1 := hs1.2.2.2.2.2.2.2.2.2.1 ha;have ⟨hL2,_⟩ := hs2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h12_1 : _fz rot (rot (rot d)) = 12 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h13_2 : _fz rot (rot.symm (rot.symm e)) = 13 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,_,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  exact False.elim ((qI (qc t.fst)).1.2.2.1
   (qb rot rfl ht3)
   (qb rot (qg rot q1 t) (hsL.trans h12_1))
   (qb rot (qx rot q1 t) (hsR.trans h13_2)))
 ·
  have ⟨hL2,hb2⟩ := hs2.2.2.2.2.2.2.1 hb
  rcases zf rot q7 q1 qc hF11 heF hL2 hb2 with ⟨h3,_,_⟩ | ⟨_,hLC,_⟩
  .
   have : _fz rot (rot e) = 13 := by rw[← hs2.2.1,hb];rfl
   omega
  .
   have hprev : (_fs rot).symm e = d := qD (_fs rot) d
   rw[hprev] at hLC
   have hL1 := hs1.2.2.2.2.2.2.2.2.2.1 ha;rw[hL1] at hLC;simp at hLC
 ·
  have hL1 := hs1.2.2.2.2.2.2.2.2.2.1 ha;have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h12_1 : _fz rot (rot (rot d)) = 12 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h4_2 : _fz rot (rot.symm (rot.symm e)) = 4 := by
   rw[(qi rot q1 (by rw[hL2];rfl)).2.1,hrr2]
  have ⟨ht3,hopp,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  have hLt := (qI (qc t.fst)).1.2.2.2.2.2.1
   (qb rot rfl ht3)
   (qb rot (qx rot q1 t) (hsR.trans h4_2))
   (qb rot (qg rot q1 t) (hsL.trans h12_1))
  exact False.elim (hnoSp t.fst (wf rot hF11 hLt (by omega) (by omega) ht3 hopp))
 ·
  have hL1 := hs1.2.2.2.2.2.2.2.2.2.1 ha;have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h12_1 : _fz rot (rot (rot d)) = 12 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h3_2 : _fz rot (rot.symm (rot.symm e)) = 3 := by
   rw[(qi rot q1 (by rw[hL2];rfl)).2.1,hrr2]
  have ⟨ht3,hopp,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  have hLt := (qI (qc t.fst)).1.2.2.2.2.2.2.1
   (qX rot rfl (qx rot q1 t) (zj rot q7 q1 t).symm ht3 (hsR.trans h3_2))
   (qb rot (qg rot q1 t) (hsL.trans h12_1))
  exact False.elim (hnoSp t.fst (zw rot hF11
   (hLt.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))) ht3 hopp))
 ·
  have hL1 := hs1.2.2.2.2.2.2.2.2.2.1 ha;have hL2 := hs2.2.2.2.2.2.2.2.2.2.2.1 hb
  have hr3 : _fz rot (rot d) = 3 := by rw[← hs1.2.1,ha];rfl
  have h12_1 : _fz rot (rot (rot d)) = 12 := by
   rw[qH rot q1 (by rw[hL1];rfl),← hs1.1,ha];rfl
  have h12_2 : _fz rot (rot.symm (rot.symm e)) = 12 := by
   rw[qG rot q1 (by rw[hL2];rfl),← hs2.2.1,hb];rfl
  have ⟨ht3,_,hsL,hsR⟩ := hapex_sz hr3
  set t := _fs rot (rot d)
  exact False.elim ((qI (qc t.fst)).1.2.1
   (qb rot rfl ht3)
   (qt rot q7 q1 t (hsR.trans h12_2) (hsL.trans h12_1)))
lemma w2 (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  {x : G.Dart} (hlen : (q0 rot x.fst).length = 3)
  {a b c : ℕ} (hab : a <= b) (hbc : b <= c)
  (hperm : [_fz rot x,_fz rot (rot x),_fz rot (rot.symm x)].Perm [a,b,c]) :
  q0 rot x.fst = [a,b,c] := by
 have hsub : ({x,rot x,rot.symm x} : Finset G.Dart) ⊆ qd G x.fst := by
  intro z hz;simp only[_mN,_mS] at hz
  rcases hz with rfl | rfl | rfl
  . exact (q6 _ _).mpr rfl
  . exact (q6 _ _).mpr (qx rot q1 x)
  . exact (q6 _ _).mpr (qg rot q1 x)
 have hc3 : ({x,rot x,rot.symm x} : Finset G.Dart).card = 3 := by
  rw[Finset.card_insert_of_notMem (by simp [(zj rot q7 q1 x).symm,(z2 rot q7 q1 x).symm]),
   Finset.card_pair (zy rot q7 q1 x)]
 have heq : qd G x.fst = {x,rot x,rot.symm x} :=
  (Finset.eq_of_subset_of_card_le hsub (by rw[wu,← zq,hlen,hc3])).symm
 have hperm' : [_fz rot x,_fz rot (rot x),_fz rot (rot.symm x)].Perm (q0 rot x.fst) := by
  have hsort : ((q0 rot x.fst : Multiset ℕ)) = (qd G x.fst).val.map (_fz rot) := Multiset.sort_eq _ _
  rw[← Multiset.coe_eq_coe,hsort,heq]
  simp [(zj rot q7 q1 x).symm,(z2 rot q7 q1 x).symm,
   zy rot q7 q1 x];rfl
 exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  (j0 rot x.fst) (by simp;omega) (hperm'.symm.trans hperm)
lemma yx (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d₁ : G.Dart} (hd1F : d₁ ∈ q2 rot F)
  (h1 : qC rot d₁ = .D2L) (h2 : qC rot (_fs rot d₁) = .D1)
  (h3 : qC rot (_fs rot (_fs rot d₁)) = .D2R) : False := by
 set d₂ := _fs rot d₁;set d₃ := _fs rot d₂
 have hd2F : d₂ ∈ q2 rot F := q9 rot F hd1F
 have hd3F : d₃ ∈ q2 rot F := q9 rot F hd2F
 have hs1 := qU rot q7 q1 qc hF11 hd1F (hnoW d₁ hd1F)
 have hs2 := qU rot q7 q1 qc hF11 hd2F (hnoW d₂ hd2F)
 have hs3 := qU rot q7 q1 qc hF11 hd3F (hnoW d₃ hd3F)
 have hr1 : _fz rot (rot d₁) = 3 := by rw[← hs1.2.1,h1];rfl
 have hr2 : _fz rot (rot d₂) = 3 := by rw[← hs2.2.1,h2];rfl
 have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2
 have ⟨hL3,hrr3⟩ := hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h3
 have hdeg4_2 : (q0 rot d₂.fst).length = 4 := by rw[hL2];rfl
 have hdeg4_3 : (q0 rot d₃.fst).length = 4 := by rw[hL3];rfl
 have ht1_p := zZ rot hd1F hr1
 have ht2_p := zZ rot hd2F hr2
 set t₁ := _fs rot (rot d₁)
 set t₂ := _fs rot (rot d₂)
 have ht1_3 : _fz rot t₁ = 3 := ht1_p.1
 have ht1_l3 : _fz rot (rot.symm t₁) = 3 := by rw[ht1_p.2.2.2.2.2.1,hrr1]
 have ht1_r4 : _fz rot (rot t₁) = 4 := by
  rw[ht1_p.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_2).2.1,hrr2]
 have ht2_3 : _fz rot t₂ = 3 := ht2_p.1
 have ht2_l4 : _fz rot (rot.symm t₂) = 4 := by rw[ht2_p.2.2.2.2.2.1,hrr2]
 have ht2_r3 : _fz rot (rot t₂) = 3 := by
  rw[ht2_p.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_3).2.1,hrr3]
 have hw1_c := (qI (qc t₁.fst)).2.1
  (qX rot rfl (qg rot q1 t₁) (z2 rot q7 q1 t₁).symm ht1_3 ht1_l3)
  (qb rot (qx rot q1 t₁) ht1_r4)
 rcases hw1_c with hTS | ⟨a,ha5,ha11,hLa⟩
 . exact hnoSp t₁.fst (zn rot hF11 hTS ht1_3 ht1_p.2.1)
 have hq1_fst : (rot t₁).fst = t₁.fst := qx rot q1 t₁
 have hdeg4_w1 : (q0 rot t₁.fst).length = 4 := by rw[hLa];rfl
 have ha_sz : _fz rot (rot (rot t₁)) = a := by
  have hp := (qi rot q1 hdeg4_w1).2.2.2.2.2
  rw[hLa,ht1_3,ht1_r4,ht1_l3] at hp
  have hs := hp.sum_eq;simp at hs;omega
 by_cases ha7 : a <= 7
 .
  exact hnoSp (rot t₁).fst (wa rot q7 q1 hF11
   (by rw[hq1_fst];exact hLa) (by omega) ht1_r4
   (Or.inl ⟨ha_sz,by rw[qD];exact ht1_p.2.1⟩))
 have hw3_c := (qI (qc t₂.fst)).2.1
  (qX rot rfl (qx rot q1 t₂) (zj rot q7 q1 t₂).symm ht2_3 ht2_r3)
  (qb rot (qg rot q1 t₂) ht2_l4)
 rcases hw3_c with hTS | ⟨b,hb5,hb11,hLb⟩
 . exact hnoSp t₂.fst (zn rot hF11 hTS ht2_3 ht2_p.2.1)
 have hq3_fst : (rot.symm t₂).fst = t₂.fst := qg rot q1 t₂
 have hdeg4_w3 : (q0 rot t₂.fst).length = 4 := by rw[hLb];rfl
 have hb_sz : _fz rot (rot.symm (rot.symm t₂)) = b := by
  rw[(qi rot q1 hdeg4_w3).2.1]
  have hp := (qi rot q1 hdeg4_w3).2.2.2.2.2
  rw[hLb,ht2_3,ht2_r3,ht2_l4] at hp
  have hs := hp.sum_eq;simp at hs;omega
 by_cases hb7 : b <= 7
 .
  exact hnoSp (rot.symm t₂).fst (wa rot q7 q1 hF11
   (by rw[hq3_fst];exact hLb) (by omega) ht2_l4
   (Or.inr ⟨hb_sz,by rw[qs];exact ht2_p.2.1⟩))
 set q₀ := rot t₁
 set q₁ := _fs rot q₀
 set q₂ := _fs rot q₁
 set q₃ := _fs rot q₂
 have hq1_4 : _fz rot q₁ = 4 := by rw[qo,ht1_r4]
 have hq1_la : _fz rot (rot.symm q₁) = a := by rw[q8,ha_sz]
 have hfq2 : _fs rot q₂ = t₁.symm := by
  have hcyc := qq rot q₀;rw[ht1_r4] at hcyc
  have hft1s : _fs rot t₁.symm = q₀ := by change rot t₁.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
  exact (_fs rot).injective (by simpa[q₁,q₂,q₃,hft1s,Function.iterate_succ_apply'] using hcyc)
 have hq2_eq : q₂ = rot.symm t₂ := by
  have h1' : _fs rot (rot.symm t₂) = t₁.symm := by
   change rot (rot.symm t₂).symm = _
   rw[ht2_p.2.2.2.1,SimpleGraph.Dart.symm_symm,ht1_p.2.2.2.2.2.2.1,(qi rot q1 hdeg4_2).2.1]
  exact (_fs rot).injective (hfq2.trans h1'.symm)
 have hq1_rb : _fz rot (rot q₁) = b := by
  rw[← q8,show _fs rot q₁ = q₂ from rfl,hq2_eq,hb_sz]
 have hfilt_ge2 : 2 <= ((q0 rot q₁.fst).filter (fun k => decide (8 <= k /\ k <= 11))).length := by
  have hsub : ({rot q₁,rot.symm q₁} : Finset G.Dart) ⊆
    (qd G q₁.fst).filter (fun e => 8 <= _fz rot e /\ _fz rot e <= 11) := by
   intro e he;simp only[_mN,_mS] at he
   rcases he with rfl | rfl
   . exact _mF.mpr ⟨(q6 _ _).mpr (qx rot q1 q₁),by omega,by omega⟩
   . exact _mF.mpr ⟨(q6 _ _).mpr (qg rot q1 q₁),by omega,by omega⟩
  have hcard_eq : ((qd G q₁.fst).filter (fun e => 8 <= _fz rot e /\ _fz rot e <= 11)).card =
    ((q0 rot q₁.fst).filter (fun k => decide (8 <= k /\ k <= 11))).length := by
   unfold q0
   have hcoe : (((qd G q₁.fst).val.map (_fz rot)).sort (· <= ·) : Multiset ℕ) =
     (qd G q₁.fst).val.map (_fz rot) := Multiset.sort_eq _ _
   have h1' : (((((qd G q₁.fst).val.map (_fz rot)).sort (· <= ·)).filter
     (fun k => decide (8 <= k /\ k <= 11))) : Multiset ℕ) =
     Multiset.filter (fun k => 8 <= k /\ k <= 11) ((qd G q₁.fst).val.map (_fz rot)) := by
    conv_rhs => rw[← hcoe];rw[Multiset.filter_coe]
   have h2' := congrArg Multiset.card h1'
   simp only[Multiset.coe_card,Multiset.filter_map,Multiset.card_map] at h2';rw[h2'];rfl
  linarith [Finset.card_le_card hsub,Finset.card_pair (zy rot q7 q1 q₁)]
 exact (qI (qc q₁.fst)).2.2.1 (qb rot rfl hq1_4) hfilt_ge2
lemma jJ (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d₁ : G.Dart} (hd1F : d₁ ∈ q2 rot F)
  (h1 : qC rot d₁ = .D1) (h2 : qC rot (_fs rot d₁) = .D2R) :
  qC rot (_fs rot (_fs rot d₁)) ≠ .D6R /\
  ¬(qC rot (_fs rot (_fs rot d₁)) = .D2L /\
   qC rot (_fs rot (_fs rot (_fs rot d₁))) = .AR) := by
 set d₂ := _fs rot d₁;set d₃ := _fs rot d₂;set d₄ := _fs rot d₃
 have hd2F : d₂ ∈ q2 rot F := q9 rot F hd1F
 have hd3F : d₃ ∈ q2 rot F := q9 rot F hd2F
 have hd4F : d₄ ∈ q2 rot F := q9 rot F hd3F
 have hs1 := qU rot q7 q1 qc hF11 hd1F (hnoW d₁ hd1F)
 have hs2 := qU rot q7 q1 qc hF11 hd2F (hnoW d₂ hd2F)
 have hs3 := qU rot q7 q1 qc hF11 hd3F (hnoW d₃ hd3F)
 have hs4 := qU rot q7 q1 qc hF11 hd4F (hnoW d₄ hd4F)
 have hr1 : _fz rot (rot d₁) = 3 := by rw[← hs1.2.1,h1];rfl
 have hr2 : _fz rot (rot d₂) = 4 := by rw[← hs2.2.1,h2];rfl
 have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2
 have hdeg4_2 : (q0 rot d₂.fst).length = 4 := by rw[hL2];rfl
 have ht1_p := zZ rot hd1F hr1
 set t₁ := _fs rot (rot d₁)
 have ht1_3 : _fz rot t₁ = 3 := ht1_p.1
 have ht1_l4 : _fz rot (rot.symm t₁) = 4 := by rw[ht1_p.2.2.2.2.2.1,hrr1]
 have ht1_r3 : _fz rot (rot t₁) = 3 := by
  rw[ht1_p.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_2).2.1,hrr2]
 have hw1_c := (qI (qc t₁.fst)).2.1
  (qX rot rfl (qx rot q1 t₁) (zj rot q7 q1 t₁).symm ht1_3 ht1_r3)
  (qb rot (qg rot q1 t₁) ht1_l4)
 have ha_ge6 : ∃ a,6 <= a /\ a <= 11 /\ _fz rot (rot (rot t₁)) = a := by
  rcases hw1_c with hTS | ⟨a,ha5,ha11,hLa⟩
  . exact False.elim (hnoSp t₁.fst (zn rot hF11 hTS ht1_3 ht1_p.2.1))
  have hdeg4_w1 : (q0 rot t₁.fst).length = 4 := by rw[hLa];rfl
  have ha_sz : _fz rot (rot (rot t₁)) = a := by
   have hp := (qi rot q1 hdeg4_w1).2.2.2.2.2
   rw[hLa,ht1_3,ht1_r3,ht1_l4] at hp
   have hs := hp.sum_eq;simp at hs;omega
  by_cases ha5' : a = 5
  .
   subst ha5'
   have hq_fst : (rot.symm t₁).fst = t₁.fst := qg rot q1 t₁
   have hrrs : rot.symm (rot.symm t₁) = rot (rot t₁) := (qi rot q1 hdeg4_w1).2.1
   exact False.elim (hnoSp (rot.symm t₁).fst (wa rot q7 q1 hF11
    (by rw[hq_fst];exact hLa) (Or.inl rfl) ht1_l4
    (Or.inr ⟨by rw[hrrs];exact ha_sz,by rw[qs];exact ht1_p.2.1⟩)))
  . exact ⟨a,by omega,ha11,ha_sz⟩
 obtain ⟨a,ha6,ha11,ha_sz⟩ := ha_ge6
 have hsq := y9 rot q7 q1 hd2F hr2
 set s₁ := _fs rot (rot d₂);set s₂ := _fs rot s₁
 have hs1_4 : _fz rot s₁ = 4 := hsq.1
 have hs2_4 : _fz rot s₂ = 4 := hsq.2.1
 have hs1_l3 : _fz rot (rot.symm s₁) = 3 := by rw[hsq.2.2.2.2.2.2.2.2.2.2.2.1,hrr2]
 have hs1_lla : _fz rot (rot.symm (rot.symm s₁)) = a := by
  have hft : _fs rot (rot t₁) = rot.symm s₁ := by
   have hcyc := qq rot t₁.symm
   have hts3 : _fz rot t₁.symm = 3 := by rw[← qh,ht1_r3]
   have hfts : _fs rot t₁.symm = rot t₁ := by change rot t₁.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
   have hf2 : _fs rot (_fs rot (rot t₁)) = t₁.symm := by
    rw[hts3,Function.iterate_succ_apply,hfts] at hcyc;simpa using hcyc
   have hfs1s : _fs rot (rot.symm s₁) = t₁.symm := by
    rw[hsq.2.2.2.2.2.2.2.2.2.1];change rot (rot d₂).symm.symm = _
    rw[SimpleGraph.Dart.symm_symm,ht1_p.2.2.2.2.2.2.1,(qi rot q1 hdeg4_2).2.1]
   exact (_fs rot).injective (hf2.trans hfs1s.symm)
  rw[← hft,qz,← qh,ha_sz]
 have hs1_r3 : _fz rot (rot s₁) = 3 := by
  have hne : rot.symm (rot.symm s₁) ≠ s₁ := fun h =>
   zL rot q7 q1 s₁ (by calc rot (rot s₁) = rot (rot (rot.symm (rot.symm s₁))) := by rw[h]
    _ = s₁ := by rw[qs,qs])
  have hc := (qI (qc s₁.fst)).1.2.2.2.2.2.2.2.2.2.2
   (qb rot (qg rot q1 s₁) hs1_l3)
   (qb rot rfl hs1_4)
   ⟨a,(qu rot _ _).mpr ⟨rot.symm (rot.symm s₁),by rw[qg rot q1,qg rot q1],hs1_lla⟩,ha6,by omega⟩
  rcases hc with hlen3 | ⟨hlen4,hcnt3_2⟩
  .
   exfalso
   have hs1_ra : _fz rot (rot s₁) = a := by
    rw[← qG rot q1 hlen3];exact hs1_lla
   have hLs1 : q0 rot s₁.fst = [3,4,a] := w2 rot q7 q1 hlen3 (by omega) (by omega)
    (by
      rw[hs1_4,hs1_ra,hs1_l3]
      exact (List.Perm.swap a 4 [3]).trans ((List.Perm.cons a (List.Perm.swap 3 4 [])).trans
       ((List.Perm.swap 3 a [4]).trans (List.Perm.cons 3 (List.Perm.swap 4 a [])))))
   exact hnoSp s₁.fst (w3 rot hF11 hLs1 (by omega) (by omega)
    hs1_4 hs1_l3 (qg rot q1 s₁) hsq.2.2.2.2.2.2.2.1)
  .
   have hp := (qi rot q1 hlen4).2.2.2.2.2
   have hrr_eq : rot (rot s₁) = rot.symm (rot.symm s₁) := (qi rot q1 hlen4).2.1.symm
   rw[hs1_4,hrr_eq,hs1_lla,hs1_l3] at hp
   have hc3 := hp.count_eq (a := 3)
   rw[hcnt3_2] at hc3
   simp only[List.count_cons,List.count_nil,_bE] at hc3
   split_ifs at hc3 <;> omega
 have hs2_l3 : _fz rot (rot.symm s₂) = 3 := by rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hs1_r3]
 refine ⟨?_,?_⟩
 ·
  intro h3
  have hL3 := hs3.2.2.2.2.2.2.2.2.2.2.2.2.1 h3
  have hs2_r6 : _fz rot (rot s₂) = 6 := by
   rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,qG rot q1 (by rw[hL3];rfl),← hs3.2.1,h3];rfl
  have hc := (qI (qc s₂.fst)).1.2.2.2.2.2.2.2.2.2.2
   (qb rot (qg rot q1 s₂) hs2_l3)
   (qb rot rfl hs2_4)
   ⟨6,(qu rot _ _).mpr ⟨rot s₂,qx rot q1 s₂,hs2_r6⟩,by omega,by omega⟩
  rcases hc with hlen3 | ⟨hlen4,hcnt3_2⟩
  .
   have hLs2 : q0 rot s₂.fst = [3,4,6] := w2 rot q7 q1 hlen3 (by omega) (by omega)
    (by rw[hs2_4,hs2_r6,hs2_l3];decide)
   exact hnoSp s₂.fst (j1 rot hF11 hLs2 hs2_4 hsq.2.2.2.2.2.2.1)
  .
   have hLs2 : q0 rot s₂.fst = [3,3,4,6] := by
    have hp := (qi rot q1 hlen4).2.2.2.2.2
    rw[hs2_4,hs2_r6,hs2_l3] at hp
    have hc3 := hp.count_eq (a := 3);rw[hcnt3_2] at hc3
    simp only[List.count_cons,List.count_nil,_bE] at hc3
    have hrr3 : _fz rot (rot (rot s₂)) = 3 := by split_ifs at hc3 <;> omega
    rw[hrr3] at hp
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
     (j0 rot s₂.fst) (by decide) (hp.symm.trans (by decide))
   exact hnoSp s₂.fst (wV rot hF11 hLs2 hs2_4 (Or.inl hs2_r6) hsq.2.2.2.2.2.2.1)
 ·
  rintro ⟨h3,h4⟩
  have ⟨hL3,hrr3⟩ := hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3
  have ⟨hL4,_⟩ := hs4.2.2.2.2.1 h4
  have hdeg4_3 : (q0 rot d₃.fst).length = 4 := by rw[hL3];rfl
  have hr3 : _fz rot (rot d₃) = 3 := by rw[← hs3.2.1,h3];rfl
  have hs2_r3 : _fz rot (rot s₂) = 3 := by
   rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_3).2.1,hrr3]
  have hw3_c := (qI (qc s₂.fst)).2.1
   (qt rot q7 q1 s₂ hs2_r3 hs2_l3)
   (qb rot rfl hs2_4)
  rcases hw3_c with hTS | ⟨b,hb5,hb11,hLb⟩
  . exact hnoSp s₂.fst (wo rot hF11 hTS hs2_4 hsq.2.2.2.2.2.2.1)
  have hdeg4_w3 : (q0 rot s₂.fst).length = 4 := by rw[hLb];rfl
  have hb_sz : _fz rot (rot (rot s₂)) = b := by
   have hp := (qi rot q1 hdeg4_w3).2.2.2.2.2
   rw[hLb,hs2_4,hs2_r3,hs2_l3] at hp
   have hs := hp.sum_eq;simp at hs;omega
  have ht4_p := zZ rot hd3F hr3
  set t₄ := _fs rot (rot d₃)
  have ht4_3 : _fz rot t₄ = 3 := ht4_p.1
  have ht4_l3 : _fz rot (rot.symm t₄) = 3 := by rw[ht4_p.2.2.2.2.2.1,hrr3]
  have ht4_r13 : _fz rot (rot t₄) = 13 := by
   rw[ht4_p.2.2.2.2.2.2.2.2,qG rot q1 (by rw[hL4];rfl),← hs4.2.1,h4];rfl
  have ht4_llb : _fz rot (rot.symm (rot.symm t₄)) = b := by
   have hfz : _fs rot (rot s₂) = rot.symm t₄ := by
    have hcyc := qq rot (rot.symm t₄)
    have hfz0 : _fs rot (rot.symm t₄) = s₂.symm := by
     change rot (rot.symm t₄).symm = _
     rw[ht4_p.2.2.2.1,SimpleGraph.Dart.symm_symm]
     have h1' : rot s₂.symm = rot.symm d₃ := by rw[qz];exact hsq.2.2.1
     have h2' : s₂.symm = rot.symm (rot.symm d₃) := by
      calc
       s₂.symm = rot.symm (rot s₂.symm) := (qD rot _).symm
       _ = rot.symm (rot.symm d₃) := congrArg rot.symm h1'
     rw[h2',(qi rot q1 hdeg4_3).2.1]
    have hfs2s : _fs rot s₂.symm = rot s₂ := by change rot s₂.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    rw[ht4_l3,Function.iterate_succ_apply,hfz0,Function.iterate_succ_apply,hfs2s] at hcyc
    simpa using hcyc
   rw[← hfz,qz,← qh,hb_sz]
  exact (qI (qc t₄.fst)).2.2.2.1
   (qX rot rfl (qg rot q1 t₄) (z2 rot q7 q1 t₄).symm ht4_3 ht4_l3)
   (qb rot (qx rot q1 t₄) ht4_r13)
   b ((qu rot _ _).mpr ⟨rot.symm (rot.symm t₄),by rw[qg rot q1,qg rot q1],ht4_llb⟩)
   (by omega) hb11
lemma jK (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d₂ : G.Dart} (hd2F : d₂ ∈ q2 rot F)
  (h2 : qC rot d₂ = .D2L) (h3 : qC rot (_fs rot d₂) = .D1) :
  qC rot ((_fs rot).symm d₂) ≠ .D6L /\
  ¬(qC rot ((_fs rot).symm d₂) = .D2R /\
   qC rot ((_fs rot).symm ((_fs rot).symm d₂)) = .AL) := by
 set d₃ := _fs rot d₂
 set d₁ := (_fs rot).symm d₂
 set d₀ := (_fs rot).symm d₁
 have hfd1 : _fs rot d₁ = d₂ := qs (_fs rot) d₂
 have hfd0 : _fs rot d₀ = d₁ := qs (_fs rot) d₁
 have hd3F : d₃ ∈ q2 rot F := q9 rot F hd2F
 have hd1F : d₁ ∈ q2 rot F := qn rot F hd2F
 have hd0F : d₀ ∈ q2 rot F := qn rot F hd1F
 have hs0 := qU rot q7 q1 qc hF11 hd0F (hnoW d₀ hd0F)
 have hs1 := qU rot q7 q1 qc hF11 hd1F (hnoW d₁ hd1F)
 have hs2 := qU rot q7 q1 qc hF11 hd2F (hnoW d₂ hd2F)
 have hs3 := qU rot q7 q1 qc hF11 hd3F (hnoW d₃ hd3F)
 have hr2 : _fz rot (rot d₂) = 3 := by rw[← hs2.2.1,h2];rfl
 have hl2 : _fz rot (rot.symm d₂) = 4 := by rw[← hs2.1,h2];rfl
 have hr1 : _fz rot (rot d₁) = 4 := by rw[qw,hl2]
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2
 have ⟨hL3,hrr3⟩ := hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3
 have hdeg4_2 : (q0 rot d₂.fst).length = 4 := by rw[hL2];rfl
 have hdeg4_3 : (q0 rot d₃.fst).length = 4 := by rw[hL3];rfl
 have ht1_p := zZ rot hd2F hr2
 set t₁ := _fs rot (rot d₂)
 have ht1_3 : _fz rot t₁ = 3 := ht1_p.1
 have ht1_l3 : _fz rot (rot.symm t₁) = 3 := by rw[ht1_p.2.2.2.2.2.1,hrr2]
 have ht1_r4 : _fz rot (rot t₁) = 4 := by
  rw[ht1_p.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_3).2.1,hrr3]
 have hw1_c := (qI (qc t₁.fst)).2.1
  (qX rot rfl (qg rot q1 t₁) (z2 rot q7 q1 t₁).symm ht1_3 ht1_l3)
  (qb rot (qx rot q1 t₁) ht1_r4)
 have ha_ge6 : ∃ a,6 <= a /\ a <= 11 /\ _fz rot (rot.symm (rot.symm t₁)) = a := by
  rcases hw1_c with hTS | ⟨a,ha5,ha11,hLa⟩
  . exact False.elim (hnoSp t₁.fst (zn rot hF11 hTS ht1_3 ht1_p.2.1))
  have hdeg4_w1 : (q0 rot t₁.fst).length = 4 := by rw[hLa];rfl
  have ha_sz : _fz rot (rot (rot t₁)) = a := by
   have hp := (qi rot q1 hdeg4_w1).2.2.2.2.2
   rw[hLa,ht1_3,ht1_r4,ht1_l3] at hp
   have hs := hp.sum_eq;simp at hs;omega
  by_cases ha5' : a = 5
  .
   subst ha5'
   have hq_fst : (rot t₁).fst = t₁.fst := qx rot q1 t₁
   exact False.elim (hnoSp (rot t₁).fst (wa rot q7 q1 hF11
    (by rw[hq_fst];exact hLa) (Or.inl rfl) ht1_r4
    (Or.inl ⟨ha_sz,by rw[qD];exact ht1_p.2.1⟩)))
  . exact ⟨a,by omega,ha11,by rw[(qi rot q1 hdeg4_w1).2.1];exact ha_sz⟩
 obtain ⟨a,ha6,ha11,ha_sz⟩ := ha_ge6
 have hsq := y9 rot q7 q1 hd1F hr1
 set s₁ := _fs rot (rot d₁);set s₂ := _fs rot s₁
 have hs1_4 : _fz rot s₁ = 4 := hsq.1
 have hs2_4 : _fz rot s₂ = 4 := hsq.2.1
 have hs2_r3 : _fz rot (rot s₂) = 3 := by
  rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hfd1,(qi rot q1 hdeg4_2).2.1,hrr2]
 have hs2_rra : _fz rot (rot (rot s₂)) = a := by
  have hs2_eq_y1s : s₂ = (rot (rot d₂)).symm := by
   have h1' : _fs rot (rot (rot d₂)).symm = d₁.symm := by
    change rot (rot (rot d₂)).symm.symm = _
    rw[SimpleGraph.Dart.symm_symm,(qi rot q1 hdeg4_2).1,← zh rot d₂]
   exact (_fs rot).injective (hsq.2.2.1.trans h1'.symm)
  have hfy2 : _fs rot (rot s₂) = rot.symm t₁ := by
   have hcyc := qq rot (rot.symm t₁)
   have hf0 : _fs rot (rot.symm t₁) = rot (rot d₂) := by
    change rot (rot.symm t₁).symm = _;rw[ht1_p.2.2.2.1,SimpleGraph.Dart.symm_symm]
   have hf1 : _fs rot (rot (rot d₂)) = rot s₂ := by
    rw[hs2_eq_y1s];change rot (rot (rot d₂)).symm = _;rfl
   rw[ht1_l3,Function.iterate_succ_apply,hf0,Function.iterate_succ_apply,hf1] at hcyc
   simpa using hcyc
  have hy2s : (rot s₂).symm = rot.symm (rot.symm t₁) := by
   have h1' : rot (rot s₂).symm = rot.symm t₁ := hfy2
   calc
    (rot s₂).symm = rot.symm (rot (rot s₂).symm) := (qD rot _).symm
    _ = rot.symm (rot.symm t₁) := congrArg rot.symm h1'
  rw[qh,hy2s,ha_sz]
 have hs2_l3 : _fz rot (rot.symm s₂) = 3 := by
  have hc := (qI (qc s₂.fst)).1.2.2.2.2.2.2.2.2.2.2
   (qb rot (qx rot q1 s₂) hs2_r3)
   (qb rot rfl hs2_4)
   ⟨a,(qu rot _ _).mpr ⟨rot (rot s₂),by rw[qx rot q1,qx rot q1],hs2_rra⟩,ha6,by omega⟩
  rcases hc with hlen3 | ⟨hlen4,hcnt3_2⟩
  .
   exfalso
   have hs2_la : _fz rot (rot.symm s₂) = a := by
    rw[← qH rot q1 hlen3];exact hs2_rra
   have hLs2 : q0 rot s₂.fst = [3,4,a] := w2 rot q7 q1 hlen3 (by omega) (by omega)
    (by rw[hs2_4,hs2_r3,hs2_la];exact List.Perm.swap 3 4 [a])
   exact hnoSp s₂.fst (w3 rot hF11 hLs2 (by omega) (by omega)
    hs2_4 hs2_r3 (qx rot q1 s₂) hsq.2.2.2.2.2.2.2.2.1)
  .
   have hp := (qi rot q1 hlen4).2.2.2.2.2
   rw[hs2_4,hs2_r3,hs2_rra] at hp
   have hc3 := hp.count_eq (a := 3);rw[hcnt3_2] at hc3
   simp only[List.count_cons,List.count_nil,_bE] at hc3
   split_ifs at hc3 <;> omega
 have hs1_r3 : _fz rot (rot s₁) = 3 := by rw[← hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.1];exact hs2_l3
 refine ⟨?_,?_⟩
 ·
  intro h1
  have hL1 := hs1.2.2.2.2.2.2.2.2.2.2.2.1 h1
  have hs1_l6 : _fz rot (rot.symm s₁) = 6 := by
   rw[hsq.2.2.2.2.2.2.2.2.2.2.2.1,qH rot q1 (by rw[hL1];rfl),← hs1.1,h1];rfl
  have hc := (qI (qc s₁.fst)).1.2.2.2.2.2.2.2.2.2.2
   (qb rot (qx rot q1 s₁) hs1_r3)
   (qb rot rfl hs1_4)
   ⟨6,(qu rot _ _).mpr ⟨rot.symm s₁,qg rot q1 s₁,hs1_l6⟩,by omega,by omega⟩
  rcases hc with hlen3 | ⟨hlen4,hcnt3_2⟩
  .
   have hLs1 : q0 rot s₁.fst = [3,4,6] := w2 rot q7 q1 hlen3 (by omega) (by omega)
    (by rw[hs1_4,hs1_r3,hs1_l6];decide)
   exact hnoSp s₁.fst (j1 rot hF11 hLs1 hs1_4 hsq.2.2.2.2.2.1)
  .
   have hLs1 : q0 rot s₁.fst = [3,3,4,6] := by
    have hp := (qi rot q1 hlen4).2.2.2.2.2
    rw[hs1_4,hs1_r3,hs1_l6] at hp
    have hc3 := hp.count_eq (a := 3);rw[hcnt3_2] at hc3
    simp only[List.count_cons,List.count_nil,_bE] at hc3
    have hrr3' : _fz rot (rot (rot s₁)) = 3 := by split_ifs at hc3 <;> omega
    rw[hrr3'] at hp
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1' h2' => le_antisymm h1' h2')
     (j0 rot s₁.fst) (by decide) (hp.symm.trans (by decide))
   exact hnoSp s₁.fst (wV rot hF11 hLs1 hs1_4 (Or.inr hs1_l6) hsq.2.2.2.2.2.1)
 ·
  rintro ⟨h1,h0⟩
  have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h1
  have ⟨hL0,_⟩ := hs0.2.2.2.1 h0
  have hdeg4_1 : (q0 rot d₁.fst).length = 4 := by rw[hL1];rfl
  have hr0 : _fz rot (rot d₀) = 3 := by rw[← hs0.2.1,h0];rfl
  have hs1_l3 : _fz rot (rot.symm s₁) = 3 := by rw[hsq.2.2.2.2.2.2.2.2.2.2.2.1,hrr1]
  have hw3_c := (qI (qc s₁.fst)).2.1
   (qt rot q7 q1 s₁ hs1_r3 hs1_l3)
   (qb rot rfl hs1_4)
  rcases hw3_c with hTS | ⟨b,hb5,hb11,hLb⟩
  . exact hnoSp s₁.fst (wo rot hF11 hTS hs1_4 hsq.2.2.2.2.2.1)
  have hdeg4_w3 : (q0 rot s₁.fst).length = 4 := by rw[hLb];rfl
  have hb_sz : _fz rot (rot.symm (rot.symm s₁)) = b := by
   rw[(qi rot q1 hdeg4_w3).2.1]
   have hp := (qi rot q1 hdeg4_w3).2.2.2.2.2
   rw[hLb,hs1_4,hs1_r3,hs1_l3] at hp
   have hs := hp.sum_eq;simp at hs;omega
  have ht4_p := zZ rot hd0F hr0
  set t₄ := _fs rot (rot d₀)
  have ht4_3 : _fz rot t₄ = 3 := ht4_p.1
  have ht4_l13 : _fz rot (rot.symm t₄) = 13 := by
   rw[ht4_p.2.2.2.2.2.1,qH rot q1 (by rw[hL0];rfl),← hs0.1,h0];rfl
  have ht4_r3 : _fz rot (rot t₄) = 3 := by
   rw[ht4_p.2.2.2.2.2.2.2.2,hfd0,(qi rot q1 hdeg4_1).2.1,hrr1]
  have ht4_rrb : _fz rot (rot (rot t₄)) = b := by
   have hfz : _fs rot (rot t₄) = rot.symm s₁ := by
    have hcyc := qq rot (rot.symm s₁)
    have hf0 : _fs rot (rot.symm s₁) = rot (rot d₁) := by
     change rot (rot.symm s₁).symm = _;rw[hsq.2.2.2.2.2.2.2.2.2.1,SimpleGraph.Dart.symm_symm]
    have hf1 : _fs rot (rot (rot d₁)) = rot t₄ := by
     have ht4s : t₄.symm = rot (rot d₁) := by
      rw[ht4_p.2.2.2.2.2.2.1,hfd0,(qi rot q1 hdeg4_1).2.1]
     rw[← ht4s];change rot t₄.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    rw[hs1_l3,Function.iterate_succ_apply,hf0,Function.iterate_succ_apply,hf1] at hcyc
    simpa using hcyc
   have ht4rs : (rot t₄).symm = rot.symm (rot.symm s₁) := by
    have h1' : rot (rot t₄).symm = rot.symm s₁ := hfz
    calc
     (rot t₄).symm = rot.symm (rot (rot t₄).symm) := (qD rot _).symm
     _ = rot.symm (rot.symm s₁) := congrArg rot.symm h1'
   rw[qh,ht4rs,hb_sz]
  exact (qI (qc t₄.fst)).2.2.2.1
   (qX rot rfl (qx rot q1 t₄) (zj rot q7 q1 t₄).symm ht4_3 ht4_r3)
   (qb rot (qg rot q1 t₄) ht4_l13)
   b ((qu rot _ _).mpr ⟨rot (rot t₄),by rw[qx rot q1,qx rot q1],ht4_rrb⟩)
   (by omega) hb11
lemma jd (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d₁ : G.Dart} (hd1F : d₁ ∈ q2 rot F)
  (h1 : qC rot d₁ = .CL) (h2 : qC rot (_fs rot d₁) = .D2R) :
  qC rot (_fs rot (_fs rot d₁)) ≠ .D6R /\
  ¬(qC rot (_fs rot (_fs rot d₁)) = .D2L /\
   (qC rot (_fs rot (_fs rot (_fs rot d₁))) = .AR \/
    qC rot (_fs rot (_fs rot (_fs rot d₁))) = .D1)) := by
 set d₂ := _fs rot d₁;set d₃ := _fs rot d₂;set d₄ := _fs rot d₃
 have hd2F : d₂ ∈ q2 rot F := q9 rot F hd1F
 have hd3F : d₃ ∈ q2 rot F := q9 rot F hd2F
 have hd4F : d₄ ∈ q2 rot F := q9 rot F hd3F
 have hs1 := qU rot q7 q1 qc hF11 hd1F (hnoW d₁ hd1F)
 have hs2 := qU rot q7 q1 qc hF11 hd2F (hnoW d₂ hd2F)
 have hs3 := qU rot q7 q1 qc hF11 hd3F (hnoW d₃ hd3F)
 have hs4 := qU rot q7 q1 qc hF11 hd4F (hnoW d₄ hd4F)
 have hr1 : _fz rot (rot d₁) = 3 := by rw[← hs1.2.1,h1];rfl
 have hr2 : _fz rot (rot d₂) = 4 := by rw[← hs2.2.1,h2];rfl
 have hL1 := hs1.2.2.2.2.2.2.2.1 h1
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2
 have hdeg4_2 : (q0 rot d₂.fst).length = 4 := by rw[hL2];rfl
 have ht1_p := zZ rot hd1F hr1
 set t₁ := _fs rot (rot d₁)
 have ht1_3 : _fz rot t₁ = 3 := ht1_p.1
 have ht1_l11 : _fz rot (rot.symm t₁) = 11 := by
  rw[ht1_p.2.2.2.2.2.1,qH rot q1 (by rw[hL1];rfl),← hs1.1,h1];rfl
 have ht1_r3 : _fz rot (rot t₁) = 3 := by
  rw[ht1_p.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_2).2.1,hrr2]
 have hLw1 : q0 rot t₁.fst = [3,3,4,11] := by
  rcases (qI (qc t₁.fst)).2.2.2.2.1
   (qX rot rfl (qx rot q1 t₁) (zj rot q7 q1 t₁).symm ht1_3 ht1_r3)
   (qb rot (qg rot q1 t₁) ht1_l11) with h | h | h
  . exact False.elim (hnoSp t₁.fst (zw rot hF11 (Or.inl h) ht1_3 ht1_p.2.1))
  . exact False.elim (hnoSp t₁.fst (zw rot hF11 (Or.inr (Or.inr (Or.inl h))) ht1_3 ht1_p.2.1))
  . exact h
 have ht1_rr4 : _fz rot (rot (rot t₁)) = 4 := by
  have hp := (qi rot q1 (by rw[hLw1];rfl)).2.2.2.2.2
  rw[hLw1,ht1_3,ht1_r3,ht1_l11] at hp
  have h1' : [3,3,_fz rot (rot (rot t₁)),11].Perm [3,3,4,11] := hp.trans (by decide)
  have h2' := (List.perm_cons 3).mp ((List.perm_cons 3).mp h1')
  rcases wn h2' with ⟨h,_⟩ | ⟨_,h⟩ <;> omega
 have hsq := y9 rot q7 q1 hd2F hr2
 set s₁ := _fs rot (rot d₂);set s₂ := _fs rot s₁
 have hs1_4 : _fz rot s₁ = 4 := hsq.1
 have hs2_4 : _fz rot s₂ = 4 := hsq.2.1
 have hs1_l3 : _fz rot (rot.symm s₁) = 3 := by rw[hsq.2.2.2.2.2.2.2.2.2.2.2.1,hrr2]
 have hs1_ll4 : _fz rot (rot.symm (rot.symm s₁)) = 4 := by
  have hft : _fs rot (rot t₁) = rot.symm s₁ := by
   have hcyc := qq rot t₁.symm
   have hts3 : _fz rot t₁.symm = 3 := by rw[← qh,ht1_r3]
   have hfts : _fs rot t₁.symm = rot t₁ := by change rot t₁.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
   have hf2 : _fs rot (_fs rot (rot t₁)) = t₁.symm := by
    rw[hts3,Function.iterate_succ_apply,hfts] at hcyc;simpa using hcyc
   have hfs1s : _fs rot (rot.symm s₁) = t₁.symm := by
    rw[hsq.2.2.2.2.2.2.2.2.2.1];change rot (rot d₂).symm.symm = _
    rw[SimpleGraph.Dart.symm_symm,ht1_p.2.2.2.2.2.2.1,(qi rot q1 hdeg4_2).2.1]
   exact (_fs rot).injective (hf2.trans hfs1s.symm)
  rw[← hft,qz,← qh,ht1_rr4]
 have hne_s1 : rot.symm (rot.symm s₁) ≠ s₁ := fun h =>
  zL rot q7 q1 s₁ (by calc rot (rot s₁) = rot (rot (rot.symm (rot.symm s₁))) := by rw[h]
   _ = s₁ := by rw[qs,qs])
 have hLs1 : q0 rot s₁.fst = [3,4,4,5] := by
  rcases (qI (qc s₁.fst)).1.2.2.2.2.2.2.2.2.1
   (qb rot (qg rot q1 s₁) hs1_l3)
   (qX rot rfl (by rw[qg rot q1,qg rot q1]) hne_s1.symm hs1_4 hs1_ll4) with hTS | h
  . exact False.elim (hnoSp s₁.fst (wo rot hF11 hTS hs1_4 hsq.2.2.2.2.2.1))
  . exact h
 have hs1_r5 : _fz rot (rot s₁) = 5 := by
  have hdeg4_s1 : (q0 rot s₁.fst).length = 4 := by rw[hLs1];rfl
  have hp := (qi rot q1 hdeg4_s1).2.2.2.2.2
  rw[hs1_4,← (qi rot q1 hdeg4_s1).2.1,hs1_ll4,hs1_l3,hLs1] at hp
  have h1' : [4,_fz rot (rot s₁),4,3].Perm [4,5,4,3] := hp.trans (by decide)
  have h2' := (List.perm_cons 4).mp h1'
  rcases jm h2' with ⟨h,_⟩ | ⟨h,⟨h',_⟩ | ⟨h',_⟩⟩ | ⟨h,⟨h',_⟩ | ⟨h',_⟩⟩ <;> omega
 have hs2_l5 : _fz rot (rot.symm s₂) = 5 := by rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hs1_r5]
 refine ⟨?_,?_⟩
 ·
  intro h3
  have hL3 := hs3.2.2.2.2.2.2.2.2.2.2.2.2.1 h3
  have hs2_r6 : _fz rot (rot s₂) = 6 := by
   rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,qG rot q1 (by rw[hL3];rfl),← hs3.2.1,h3];rfl
  have hLs2 := (qI (qc s₂.fst)).2.2.2.2.2.1
   (qb rot rfl hs2_4)
   (qb rot (qg rot q1 s₂) hs2_l5)
   (qb rot (qx rot q1 s₂) hs2_r6)
  exact hnoSp s₂.fst (j2 rot hF11 hLs2 hs2_4 hs2_r6 (qx rot q1 s₂) hsq.2.2.2.2.2.2.2.2.1)
 ·
  rintro ⟨h3,h4⟩
  have ⟨hL3,hrr3⟩ := hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3
  have hdeg4_3 : (q0 rot d₃.fst).length = 4 := by rw[hL3];rfl
  have hr3 : _fz rot (rot d₃) = 3 := by rw[← hs3.2.1,h3];rfl
  have hs2_r3 : _fz rot (rot s₂) = 3 := by
   rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,(qi rot q1 hdeg4_3).2.1,hrr3]
  have hA3 := (qI (qc s₂.fst)).2.2.2.2.2.2.1
   (qb rot (qx rot q1 s₂) hs2_r3)
   (qb rot rfl hs2_4)
   (qb rot (qg rot q1 s₂) hs2_l5)
  have hLs2_cases : q0 rot s₂.fst = [3,4,5] \/ q0 rot s₂.fst = [3,3,4,5] \/ q0 rot s₂.fst = [3,4,4,5] := by
   simpa[zp,or_assoc] using hA3
  have hLs2 : q0 rot s₂.fst = [3,4,4,5] := by
   rcases hLs2_cases with h | h | h
   .
    exact False.elim (hnoSp s₂.fst (w3 rot hF11 h (by omega) (by omega)
     hs2_4 hs2_r3 (qx rot q1 s₂) hsq.2.2.2.2.2.2.2.2.1))
   .
    exact False.elim (hnoSp s₂.fst (wW rot q7 q1 hF11 h hs2_4
     (Or.inr ⟨hs2_l5,hsq.2.2.2.2.2.2.2.2.1⟩)))
   . exact h
  have hs2_rr4 : _fz rot (rot (rot s₂)) = 4 := by
   have hp := (qi rot q1 (by rw[hLs2];rfl)).2.2.2.2.2
   rw[hLs2,hs2_4,hs2_r3,hs2_l5] at hp
   have h1' : [4,3,_fz rot (rot (rot s₂)),5].Perm [4,3,4,5] := hp.trans (by decide)
   have h2' := (List.perm_cons 3).mp ((List.perm_cons 4).mp h1')
   rcases wn h2' with ⟨h,_⟩ | ⟨_,h⟩ <;> omega
  have ht4_p := zZ rot hd3F hr3
  set t₄ := _fs rot (rot d₃)
  have ht4_3 : _fz rot t₄ = 3 := ht4_p.1
  have ht4_l3 : _fz rot (rot.symm t₄) = 3 := by rw[ht4_p.2.2.2.2.2.1,hrr3]
  have ht4_ll4 : _fz rot (rot.symm (rot.symm t₄)) = 4 := by
   have hfz : _fs rot (rot s₂) = rot.symm t₄ := by
    have hcyc := qq rot (rot.symm t₄)
    have hfz0 : _fs rot (rot.symm t₄) = s₂.symm := by
     change rot (rot.symm t₄).symm = _
     rw[ht4_p.2.2.2.1,SimpleGraph.Dart.symm_symm]
     have h1' : rot s₂.symm = rot.symm d₃ := by rw[qz];exact hsq.2.2.1
     have h2' : s₂.symm = rot.symm (rot.symm d₃) := by
      calc
       s₂.symm = rot.symm (rot s₂.symm) := (qD rot _).symm
       _ = rot.symm (rot.symm d₃) := congrArg rot.symm h1'
     rw[h2',(qi rot q1 hdeg4_3).2.1]
    have hfs2s : _fs rot s₂.symm = rot s₂ := by change rot s₂.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    rw[ht4_l3,Function.iterate_succ_apply,hfz0,Function.iterate_succ_apply,hfs2s] at hcyc
    simpa using hcyc
   rw[← hfz,qz,← qh,hs2_rr4]
  rcases h4 with h4A | h4D
  .
   have ⟨hL4,_⟩ := hs4.2.2.2.2.1 h4A
   have ht4_r13 : _fz rot (rot t₄) = 13 := by
    rw[ht4_p.2.2.2.2.2.2.2.2,qG rot q1 (by rw[hL4];rfl),← hs4.2.1,h4A];rfl
   exact (qI (qc t₄.fst)).2.2.2.1
    (qX rot rfl (qg rot q1 t₄) (z2 rot q7 q1 t₄).symm ht4_3 ht4_l3)
    (qb rot (qx rot q1 t₄) ht4_r13)
    4 ((qu rot _ _).mpr ⟨rot.symm (rot.symm t₄),by rw[qg rot q1,qg rot q1],ht4_ll4⟩)
    (by omega) (by omega)
  .
   have ⟨hL4,hrr4⟩ := hs4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h4D
   have ht4_r4 : _fz rot (rot t₄) = 4 := by
    rw[ht4_p.2.2.2.2.2.2.2.2,(qi rot q1 (by rw[hL4];rfl)).2.1,hrr4]
   by_cases heq4 : rot.symm (rot.symm t₄) = rot t₄
   ·
    have hdeg3_w4 : Nat.card (G.neighborSet t₄.fst) = 3 := by
     have h3cyc : rot^[3] t₄ = t₄ := by
      have h1' : rot (rot (rot.symm (rot.symm t₄))) = rot (rot (rot t₄)) := congrArg (fun z => rot (rot z)) heq4
      rw[qs,qs] at h1';exact h1'.symm
     by_contra hne
     have hge := q7 t₄.fst
     have := zI rot q1 t₄ (i := 3) (j := 0) (by omega) (by omega) h3cyc
     omega
    have hlen3 : (q0 rot t₄.fst).length = 3 := by rw[zq,hdeg3_w4]
    have hLw4 : q0 rot t₄.fst = [3,3,4] := w2 rot q7 q1 hlen3 (by omega) (by omega)
     (by rw[ht4_3,ht4_r4,ht4_l3];decide)
    exact hnoSp t₄.fst (zn rot hF11 (by simp [qL,hLw4]) ht4_3 ht4_p.2.1)
   .
    have hLw4 := (qI (qc t₄.fst)).2.2.2.2.2.2.2.1
     (qX rot rfl (qg rot q1 t₄) (z2 rot q7 q1 t₄).symm ht4_3 ht4_l3)
     (qX rot (qx rot q1 t₄) (by rw[qg rot q1,qg rot q1]) (Ne.symm heq4) ht4_r4 ht4_ll4)
    exact hnoSp t₄.fst (zn rot hF11 (by simp [qL,hLw4]) ht4_3 ht4_p.2.1)
lemma je (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d₂ : G.Dart} (hd2F : d₂ ∈ q2 rot F)
  (h2 : qC rot d₂ = .D2L) (h3 : qC rot (_fs rot d₂) = .CR) :
  qC rot ((_fs rot).symm d₂) ≠ .D6L /\
  ¬(qC rot ((_fs rot).symm d₂) = .D2R /\
   (qC rot ((_fs rot).symm ((_fs rot).symm d₂)) = .AL \/
    qC rot ((_fs rot).symm ((_fs rot).symm d₂)) = .D1)) := by
 set d₃ := _fs rot d₂
 set d₁ := (_fs rot).symm d₂
 set d₀ := (_fs rot).symm d₁
 have hfd1 : _fs rot d₁ = d₂ := qs (_fs rot) d₂
 have hfd0 : _fs rot d₀ = d₁ := qs (_fs rot) d₁
 have hd3F : d₃ ∈ q2 rot F := q9 rot F hd2F
 have hd1F : d₁ ∈ q2 rot F := qn rot F hd2F
 have hd0F : d₀ ∈ q2 rot F := qn rot F hd1F
 have hs0 := qU rot q7 q1 qc hF11 hd0F (hnoW d₀ hd0F)
 have hs1 := qU rot q7 q1 qc hF11 hd1F (hnoW d₁ hd1F)
 have hs2 := qU rot q7 q1 qc hF11 hd2F (hnoW d₂ hd2F)
 have hs3 := qU rot q7 q1 qc hF11 hd3F (hnoW d₃ hd3F)
 have hr2 : _fz rot (rot d₂) = 3 := by rw[← hs2.2.1,h2];rfl
 have hl2 : _fz rot (rot.symm d₂) = 4 := by rw[← hs2.1,h2];rfl
 have hr1 : _fz rot (rot d₁) = 4 := by rw[qw,hl2]
 have ⟨hL2,hrr2⟩ := hs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2
 have hL3 := hs3.2.2.2.2.2.2.2.2.1 h3
 have hdeg4_2 : (q0 rot d₂.fst).length = 4 := by rw[hL2];rfl
 have ht1_p := zZ rot hd2F hr2
 set t₁ := _fs rot (rot d₂)
 have ht1_3 : _fz rot t₁ = 3 := ht1_p.1
 have ht1_l3 : _fz rot (rot.symm t₁) = 3 := by rw[ht1_p.2.2.2.2.2.1,hrr2]
 have ht1_r11 : _fz rot (rot t₁) = 11 := by
  rw[ht1_p.2.2.2.2.2.2.2.2,qG rot q1 (by rw[hL3];rfl),← hs3.2.1,h3];rfl
 have hLw1 : q0 rot t₁.fst = [3,3,4,11] := by
  rcases (qI (qc t₁.fst)).2.2.2.2.1
   (qX rot rfl (qg rot q1 t₁) (z2 rot q7 q1 t₁).symm ht1_3 ht1_l3)
   (qb rot (qx rot q1 t₁) ht1_r11) with h | h | h
  . exact False.elim (hnoSp t₁.fst (zw rot hF11 (Or.inl h) ht1_3 ht1_p.2.1))
  . exact False.elim (hnoSp t₁.fst (zw rot hF11 (Or.inr (Or.inr (Or.inl h))) ht1_3 ht1_p.2.1))
  . exact h
 have ht1_ll4 : _fz rot (rot.symm (rot.symm t₁)) = 4 := by
  have hdeg4_w1 : (q0 rot t₁.fst).length = 4 := by rw[hLw1];rfl
  rw[(qi rot q1 hdeg4_w1).2.1]
  have hp := (qi rot q1 hdeg4_w1).2.2.2.2.2
  rw[hLw1,ht1_3,ht1_r11,ht1_l3] at hp
  have h1' : [3,11,_fz rot (rot (rot t₁)),3].Perm [3,11,4,3] := hp.trans (by decide)
  have h2' := (List.perm_cons 11).mp ((List.perm_cons 3).mp h1')
  rcases wn h2' with ⟨h,_⟩ | ⟨_,h⟩ <;> omega
 have hsq := y9 rot q7 q1 hd1F hr1
 set s₁ := _fs rot (rot d₁);set s₂ := _fs rot s₁
 have hs1_4 : _fz rot s₁ = 4 := hsq.1
 have hs2_4 : _fz rot s₂ = 4 := hsq.2.1
 have hs2_r3 : _fz rot (rot s₂) = 3 := by
  rw[hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hfd1,(qi rot q1 hdeg4_2).2.1,hrr2]
 have hs2_rr4 : _fz rot (rot (rot s₂)) = 4 := by
  have hs2_eq_y1s : s₂ = (rot (rot d₂)).symm := by
   have h1' : _fs rot (rot (rot d₂)).symm = d₁.symm := by
    change rot (rot (rot d₂)).symm.symm = _
    rw[SimpleGraph.Dart.symm_symm,(qi rot q1 hdeg4_2).1,← zh rot d₂]
   exact (_fs rot).injective (hsq.2.2.1.trans h1'.symm)
  have hfy2 : _fs rot (rot s₂) = rot.symm t₁ := by
   have hcyc := qq rot (rot.symm t₁)
   have hf0 : _fs rot (rot.symm t₁) = rot (rot d₂) := by
    change rot (rot.symm t₁).symm = _;rw[ht1_p.2.2.2.1,SimpleGraph.Dart.symm_symm]
   have hf1 : _fs rot (rot (rot d₂)) = rot s₂ := by
    rw[hs2_eq_y1s];change rot (rot (rot d₂)).symm = _;rfl
   rw[ht1_l3,Function.iterate_succ_apply,hf0,Function.iterate_succ_apply,hf1] at hcyc
   simpa using hcyc
  have hy2s : (rot s₂).symm = rot.symm (rot.symm t₁) := by
   have h1' : rot (rot s₂).symm = rot.symm t₁ := hfy2
   calc
    (rot s₂).symm = rot.symm (rot (rot s₂).symm) := (qD rot _).symm
    _ = rot.symm (rot.symm t₁) := congrArg rot.symm h1'
  rw[qh,hy2s,ht1_ll4]
 have hLs2 : q0 rot s₂.fst = [3,4,4,5] := by
  rcases (qI (qc s₂.fst)).1.2.2.2.2.2.2.2.2.1
   (qb rot (qx rot q1 s₂) hs2_r3)
   (qX rot rfl (by rw[qx rot q1,qx rot q1]) (zL rot q7 q1 s₂).symm hs2_4 hs2_rr4) with hTS | h
  . exact False.elim (hnoSp s₂.fst (wo rot hF11 hTS hs2_4 hsq.2.2.2.2.2.2.1))
  . exact h
 have hs2_l5 : _fz rot (rot.symm s₂) = 5 := by
  have hp := (qi rot q1 (by rw[hLs2];rfl)).2.2.2.2.2
  rw[hs2_4,hs2_r3,hs2_rr4,hLs2] at hp
  have h1' : [4,3,4,_fz rot (rot.symm s₂)].Perm [4,3,4,5] := hp.trans (by decide)
  have h2' := (List.perm_cons 4).mp ((List.perm_cons 3).mp ((List.perm_cons 4).mp h1'))
  simpa using h2'.subset (by simp : _fz rot (rot.symm s₂) ∈ [_])
 have hs1_r5 : _fz rot (rot s₁) = 5 := by rw[← hsq.2.2.2.2.2.2.2.2.2.2.2.2.2.1];exact hs2_l5
 refine ⟨?_,?_⟩
 ·
  intro h1
  have hL1 := hs1.2.2.2.2.2.2.2.2.2.2.2.1 h1
  have hs1_l6 : _fz rot (rot.symm s₁) = 6 := by
   rw[hsq.2.2.2.2.2.2.2.2.2.2.2.1,qH rot q1 (by rw[hL1];rfl),← hs1.1,h1];rfl
  have hLs1 := (qI (qc s₁.fst)).2.2.2.2.2.1
   (qb rot rfl hs1_4)
   (qb rot (qx rot q1 s₁) hs1_r5)
   (qb rot (qg rot q1 s₁) hs1_l6)
  exact hnoSp s₁.fst (j2 rot hF11 hLs1 hs1_4 hs1_l6 (qg rot q1 s₁) hsq.2.2.2.2.2.2.2.1)
 ·
  rintro ⟨h1,h0⟩
  have ⟨hL1,hrr1⟩ := hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h1
  have hdeg4_1 : (q0 rot d₁.fst).length = 4 := by rw[hL1];rfl
  have hs1_l3 : _fz rot (rot.symm s₁) = 3 := by rw[hsq.2.2.2.2.2.2.2.2.2.2.2.1,hrr1]
  have hA3 := (qI (qc s₁.fst)).2.2.2.2.2.2.1
   (qb rot (qg rot q1 s₁) hs1_l3)
   (qb rot rfl hs1_4)
   (qb rot (qx rot q1 s₁) hs1_r5)
  have hLs1_cases : q0 rot s₁.fst = [3,4,5] \/ q0 rot s₁.fst = [3,3,4,5] \/ q0 rot s₁.fst = [3,4,4,5] := by
   simpa[zp,or_assoc] using hA3
  have hLs1 : q0 rot s₁.fst = [3,4,4,5] := by
   rcases hLs1_cases with h | h | h
   .
    exact False.elim (hnoSp s₁.fst (w3 rot hF11 h (by omega) (by omega)
     hs1_4 hs1_l3 (qg rot q1 s₁) hsq.2.2.2.2.2.2.2.1))
   .
    exact False.elim (hnoSp s₁.fst (wW rot q7 q1 hF11 h hs1_4
     (Or.inl ⟨hs1_r5,hsq.2.2.2.2.2.2.2.1⟩)))
   . exact h
  have hs1_ll4 : _fz rot (rot.symm (rot.symm s₁)) = 4 := by
   have hdeg4_s1 : (q0 rot s₁.fst).length = 4 := by rw[hLs1];rfl
   rw[(qi rot q1 hdeg4_s1).2.1]
   have hp := (qi rot q1 hdeg4_s1).2.2.2.2.2
   rw[hLs1,hs1_4,hs1_r5,hs1_l3] at hp
   have h1' : [4,5,_fz rot (rot (rot s₁)),3].Perm [4,5,4,3] := hp.trans (by decide)
   have h2' := (List.perm_cons 5).mp ((List.perm_cons 4).mp h1')
   rcases wn h2' with ⟨h,_⟩ | ⟨_,h⟩ <;> omega
  have hr0 : _fz rot (rot d₀) = 3 := by
   rcases h0 with h0A | h0D <;> [rw[← hs0.2.1,h0A];rw[← hs0.2.1,h0D]] <;> rfl
  have ht4_p := zZ rot hd0F hr0
  set t₄ := _fs rot (rot d₀)
  have ht4_3 : _fz rot t₄ = 3 := ht4_p.1
  have ht4_r3 : _fz rot (rot t₄) = 3 := by
   rw[ht4_p.2.2.2.2.2.2.2.2,hfd0,(qi rot q1 hdeg4_1).2.1,hrr1]
  have ht4_rr4 : _fz rot (rot (rot t₄)) = 4 := by
   have hfz : _fs rot (rot t₄) = rot.symm s₁ := by
    have hcyc := qq rot (rot.symm s₁)
    have hf0 : _fs rot (rot.symm s₁) = rot (rot d₁) := by
     change rot (rot.symm s₁).symm = _;rw[hsq.2.2.2.2.2.2.2.2.2.1,SimpleGraph.Dart.symm_symm]
    have hf1 : _fs rot (rot (rot d₁)) = rot t₄ := by
     have ht4s : t₄.symm = rot (rot d₁) := by
      rw[ht4_p.2.2.2.2.2.2.1,hfd0,(qi rot q1 hdeg4_1).2.1]
     rw[← ht4s];change rot t₄.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
    rw[hs1_l3,Function.iterate_succ_apply,hf0,Function.iterate_succ_apply,hf1] at hcyc
    simpa using hcyc
   have ht4rs : (rot t₄).symm = rot.symm (rot.symm s₁) := by
    have h1' : rot (rot t₄).symm = rot.symm s₁ := hfz
    calc
     (rot t₄).symm = rot.symm (rot (rot t₄).symm) := (qD rot _).symm
     _ = rot.symm (rot.symm s₁) := congrArg rot.symm h1'
   rw[qh,ht4rs,hs1_ll4]
  rcases h0 with h0A | h0D
  .
   have ⟨hL0,_⟩ := hs0.2.2.2.1 h0A
   have ht4_l13 : _fz rot (rot.symm t₄) = 13 := by
    rw[ht4_p.2.2.2.2.2.1,qH rot q1 (by rw[hL0];rfl),← hs0.1,h0A];rfl
   exact (qI (qc t₄.fst)).2.2.2.1
    (qX rot rfl (qx rot q1 t₄) (zj rot q7 q1 t₄).symm ht4_3 ht4_r3)
    (qb rot (qg rot q1 t₄) ht4_l13)
    4 ((qu rot _ _).mpr ⟨rot (rot t₄),by rw[qx rot q1,qx rot q1],ht4_rr4⟩)
    (by omega) (by omega)
  .
   have ⟨hL0,hrr0⟩ := hs0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0D
   have ht4_l4 : _fz rot (rot.symm t₄) = 4 := by rw[ht4_p.2.2.2.2.2.1,hrr0]
   by_cases heq4 : rot (rot t₄) = rot.symm t₄
   .
    have hdeg3_w4 : Nat.card (G.neighborSet t₄.fst) = 3 := by
     have h3cyc : rot^[3] t₄ = t₄ := by
      have h1' : rot (rot (rot t₄)) = rot (rot.symm t₄) := congrArg rot heq4
      rw[qs] at h1';exact h1'
     by_contra hne
     have hge := q7 t₄.fst
     have := zI rot q1 t₄ (i := 3) (j := 0) (by omega) (by omega) h3cyc
     omega
    have hlen3 : (q0 rot t₄.fst).length = 3 := by rw[zq,hdeg3_w4]
    have hLw4 : q0 rot t₄.fst = [3,3,4] := w2 rot q7 q1 hlen3 (by omega) (by omega)
     (by rw[ht4_3,ht4_r3,ht4_l4])
    exact hnoSp t₄.fst (zn rot hF11 (by simp [qL,hLw4]) ht4_3 ht4_p.2.1)
   .
    have hLw4 := (qI (qc t₄.fst)).2.2.2.2.2.2.2.1
     (qX rot rfl (qx rot q1 t₄) (zj rot q7 q1 t₄).symm ht4_3 ht4_r3)
     (qX rot (by rw[qx rot q1,qx rot q1]) (qg rot q1 t₄) heq4 ht4_rr4 ht4_l4)
    exact hnoSp t₄.fst (zn rot hF11 (by simp [qL,hLw4]) ht4_3 ht4_p.2.1)
lemma ym (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d₀ : G.Dart} (hd0F : d₀ ∈ q2 rot F)
  (h0 : qC rot d₀ = .CL) (h1 : qC rot (_fs rot d₀) = .AR)
  (h2 : qC rot (_fs rot (_fs rot d₀)) = .AL)
  (h3 : qC rot (_fs rot (_fs rot (_fs rot d₀))) = .CR) : False := by
 set d₁ := _fs rot d₀;set d₂ := _fs rot d₁;set d₃ := _fs rot d₂
 have hd1F : d₁ ∈ q2 rot F := q9 rot F hd0F
 have hd2F : d₂ ∈ q2 rot F := q9 rot F hd1F
 have hd3F : d₃ ∈ q2 rot F := q9 rot F hd2F
 have hs0 := qU rot q7 q1 qc hF11 hd0F (hnoW d₀ hd0F)
 have hs1 := qU rot q7 q1 qc hF11 hd1F (hnoW d₁ hd1F)
 have hs2 := qU rot q7 q1 qc hF11 hd2F (hnoW d₂ hd2F)
 have hs3 := qU rot q7 q1 qc hF11 hd3F (hnoW d₃ hd3F)
 have hL0 := hs0.2.2.2.2.2.2.2.1 h0
 have ⟨hL1,hb1⟩ := hs1.2.2.2.2.1 h1
 have ⟨hL2,_⟩ := hs2.2.2.2.1 h2
 have hL3 := hs3.2.2.2.2.2.2.2.2.1 h3
 have hd1_11 : _fz rot d₁ = 11 := by rw[← qa,(q3 rot F d₁).mp hd1F,hF11]
 have hd1_r13 : _fz rot (rot d₁) = 13 := by rw[← hs1.2.1,h1];rfl
 have hd1_l3 : _fz rot (rot.symm d₁) = 3 := by rw[← hs1.1,h1];rfl
 have hd2_r3 : _fz rot (rot d₂) = 3 := by rw[← hs2.2.1,h2];rfl
 have hopp1 : w8 rot d₁.fst := by
  refine ⟨rot.symm d₁,(q6 _ _).mpr (qg rot q1 d₁),hd1_l3,?_⟩
  unfold qM
  have hfs : _fs rot (rot.symm d₁) = rot d₀ := by
   rw[qz];change rot d₀.symm.symm = _;rw[SimpleGraph.Dart.symm_symm]
  rw[hfs,qa,← qh,
   qH rot q1 (by rw[hL0];rfl),← hs0.1,h0];rfl
 have hopp2 : w8 rot d₂.fst := by
  refine ⟨rot d₂,(q6 _ _).mpr (qx rot q1 d₂),hd2_r3,?_⟩
  unfold qM
  have htri := zZ rot hd2F hd2_r3
  rw[qa,htri.2.2.2.2.2.2.1,
   qG rot q1 (by rw[hL3];rfl),← hs3.2.1,h3];rfl
 have hbeta : qk rot d₁.fst = true := by
  unfold qk;rw[decide_eq_true_eq]
  refine ⟨hL1,hopp1,d₁,(q6 _ _).mpr rfl,Or.inl hd1_11,Or.inr hd1_r13,?_⟩
  rw[← qS rot q1 d₁];exact hopp2
 rw[hb1] at hbeta;simp at hbeta
lemma yb (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d : G.Dart} (hdF : d ∈ q2 rot F) :
  jc (qC rot d) (qC rot (_fs rot d))
   (qC rot (_fs rot (_fs rot d))) = false := by
 set d₁ := _fs rot d;set d₂ := _fs rot d₁
 have hd1F : d₁ ∈ q2 rot F := q9 rot F hdF
 by_contra h
 rw[Bool.eq_false_iff,not_not,y6] at h
 rcases h with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
 . exact yx rot q7 q1 qc hF11 hnoSp hnoW hdF h0 h1 h2
 . exact (jJ rot q7 q1 qc hF11 hnoSp hnoW hdF h0 h1).1 h2
 . exact (jK rot q7 q1 qc hF11 hnoSp hnoW hd1F h1 h2).1 (by rw[qD];exact h0)
 . exact (jd rot q7 q1 qc hF11 hnoSp hnoW hdF h0 h1).1 h2
 . exact (je rot q7 q1 qc hF11 hnoSp hnoW hd1F h1 h2).1 (by rw[qD];exact h0)
lemma yc (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoSp : ∀ v : Fin n,F ∉ qj rot v)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false)
  {d : G.Dart} (hdF : d ∈ q2 rot F) :
  wZ (qC rot d) (qC rot (_fs rot d))
   (qC rot (_fs rot (_fs rot d)))
   (qC rot (_fs rot (_fs rot (_fs rot d)))) = false := by
 set d₁ := _fs rot d;set d₂ := _fs rot d₁;set d₃ := _fs rot d₂
 have hd1F : d₁ ∈ q2 rot F := q9 rot F hdF
 have hd2F : d₂ ∈ q2 rot F := q9 rot F hd1F
 have hp1 : (_fs rot).symm d₂ = d₁ := qD (_fs rot) d₁
 have hp0 : (_fs rot).symm d₁ = d := qD (_fs rot) d
 by_contra h
 rw[Bool.eq_false_iff,not_not,y7] at h
 rcases h with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ |
  ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
 . exact (jJ rot q7 q1 qc hF11 hnoSp hnoW hdF h0 h1).2 ⟨h2,h3⟩
 .
  exact (jK rot q7 q1 qc hF11 hnoSp hnoW hd2F h2 h3).2
   ⟨by rw[hp1];exact h1,by rw[hp1,hp0];exact h0⟩
 . exact (jd rot q7 q1 qc hF11 hnoSp hnoW hdF h0 h1).2 ⟨h2,Or.inl h3⟩
 .
  exact (je rot q7 q1 qc hF11 hnoSp hnoW hd2F h2 h3).2
   ⟨by rw[hp1];exact h1,Or.inl (by rw[hp1,hp0];exact h0)⟩
 . exact (jd rot q7 q1 qc hF11 hnoSp hnoW hdF h0 h1).2 ⟨h2,Or.inr h3⟩
 .
  exact (je rot q7 q1 qc hF11 hnoSp hnoW hd2F h2 h3).2
   ⟨by rw[hp1];exact h1,Or.inr (by rw[hp1,hp0];exact h0)⟩
 . exact ym rot q7 q1 qc hF11 hnoW hdF h0 h1 h2 h3
lemma yC (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11)
  (hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
      z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false) :
  ∃ d₀ ∈ q2 rot F,qC rot d₀ = .D1 := by
 let P4 : ℕ -> Prop := fun k => k = 4 \/ k = 11 \/ k = 12 \/ k = 13
 have hdisj : ∀ d ∈ q2 rot F,¬(P4 (_fz rot (rot d)) /\ P4 (_fz rot (rot.symm d))) := by
  intro d hdF ⟨h1,h2⟩
  have hs := qU rot q7 q1 qc hF11 hdF (hnoW d hdF)
  rw[← hs.2.1] at h1;rw[← hs.1] at h2
  cases hst : qC rot d <;> rw[hst] at h1 h2 <;> simp [P4,zd,za] at h1 h2
 have heq_nonD1 : (q2 rot F).filter (fun d => P4 (_fz rot (rot d)) \/ P4 (_fz rot (rot.symm d))) =
   (q2 rot F).filter (fun d => qC rot d ≠ .D1) := by
  ext d;simp only[_mF]
  constructor
  .
   rintro ⟨hdF,hP⟩;refine ⟨hdF,fun hD1 => ?_⟩
   have hs := qU rot q7 q1 qc hF11 hdF (hnoW d hdF)
   rw[← hs.2.1,← hs.1,hD1] at hP;simp [P4,zd,za] at hP
  .
   rintro ⟨hdF,hne⟩;refine ⟨hdF,?_⟩
   have hs := qU rot q7 q1 qc hF11 hdF (hnoW d hdF)
   rw[← hs.2.1,← hs.1]
   cases hst : qC rot d
   . right;simp [P4,zd]
   . left;simp [P4,za]
   . right;simp [P4,zd]
   . left;simp [P4,za]
   . right;simp [P4,zd]
   . left;simp [P4,za]
   . exact absurd hst hne
   . right;simp [P4,zd]
   . left;simp [P4,za]
   . left;simp [P4,za]
   . right;simp [P4,zd]
   . right;simp [P4,zd]
   . left;simp [P4,za]
 have heven : Even ((q2 rot F).filter (fun d => qC rot d ≠ .D1)).card := by
  rw[← heq_nonD1,zi rot F P4 hdisj];exact ⟨_,by ring⟩
 have hcard11 : (q2 rot F).card = 11 := by rw[zH,hF11]
 by_contra hall
 push Not at hall
 have hfilt : (q2 rot F).filter (fun d => qC rot d ≠ .D1) = q2 rot F :=
  Finset.filter_true_of_mem hall
 rw[hfilt,hcard11] at heven
 obtain ⟨k,hk⟩ := heven;omega
theorem wX (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot)
  {F : qR rot} (hF11 : q4 rot F = 11) :
  (3 : ℚ) / 10000 <= qO rot (.face F) /\
  ((∃ v : Fin n,F ∈ qj rot v /\
    (q0 rot v = [3,3,3,5] \/ q0 rot v = [3,3,3,7] \/ q0 rot v = [3,3,4,7])) ->
   (15 : ℚ) / 1000 <= qO rot (.face F)) := by
 have hsp_b := y1 rot q7 q1 qA qv qc hF11
 refine ⟨?_,hsp_b.2⟩
 by_cases hSp : ∃ v : Fin n,F ∈ qj rot v
 . linarith [hsp_b.1 hSp]
 push Not at hSp
 by_cases hW : ∃ d ∈ q2 rot F,qZ (q0 rot d.fst) = true \/
   z0 (q0 rot d.fst) = true \/ z4 (q0 rot d.fst) = true
 .
  obtain ⟨d,hdF,hdW⟩ := hW
  linarith [yv rot q7 q1 qA qv qc hF11 hdF hdW]
 have hnoW : ∀ e ∈ q2 rot F,qZ (q0 rot e.fst) = false /\
   z0 (q0 rot e.fst) = false /\ z4 (q0 rot e.fst) = false := by
  intro e heF;push Not at hW;obtain ⟨h1,h2,h3⟩ := hW e heF
  exact ⟨Bool.eq_false_iff.mpr h1,Bool.eq_false_iff.mpr h2,Bool.eq_false_iff.mpr h3⟩
 obtain ⟨d₀,hd0F,hd0D1⟩ := yC rot q7 q1 qc hF11 hnoW
 have hd0_11 : _fz rot d₀ = 11 := by rw[← qa,(q3 rot F d₀).mp hd0F,hF11]
 let f := _fs rot
 let dartAt : Fin 11 -> G.Dart := fun i => f^[i.1] d₀
 have hdart_mem : ∀ i : Fin 11,dartAt i ∈ q2 rot F := fun i => by
  rw[q3];exact (zg rot d₀ i.1).trans ((q3 rot F d₀).mp hd0F)
 have hdart_step : ∀ i : Fin 11,
   dartAt ⟨(i.1 + 1) % 11,Nat.mod_lt _ (by omega)⟩ = f (dartAt i) := by
  intro i;dsimp only[dartAt]
  by_cases hlt : i.1 + 1 < 11
  . rw[Nat.mod_eq_of_lt hlt,Function.iterate_succ_apply']
  .
   have hi10 : i.1 = 10 := by omega
   rw[hi10];norm_num
   have hcyc := qq rot d₀;rw[hd0_11] at hcyc
   simpa[f,Function.iterate_succ_apply'] using hcyc.symm
 have hdart_step2 : ∀ i : Fin 11,
   dartAt ⟨(i.1 + 2) % 11,Nat.mod_lt _ (by omega)⟩ = f (f (dartAt i)) := by
  intro i
  have h1 := hdart_step ⟨(i.1 + 1) % 11,Nat.mod_lt _ (by omega)⟩
  have h2 := hdart_step i
  have hmod : ((i.1 + 1) % 11 + 1) % 11 = (i.1 + 2) % 11 := by omega
  rw[← h2];convert h1 using 2;exact Fin.ext hmod.symm
 have hdart_step3 : ∀ i : Fin 11,
   dartAt ⟨(i.1 + 3) % 11,Nat.mod_lt _ (by omega)⟩ = f (f (f (dartAt i))) := by
  intro i
  have h1 := hdart_step ⟨(i.1 + 2) % 11,Nat.mod_lt _ (by omega)⟩
  have h2 := hdart_step2 i
  have hmod : ((i.1 + 2) % 11 + 1) % 11 = (i.1 + 3) % 11 := by omega
  rw[← h2];convert h1 using 2;exact Fin.ext hmod.symm
 let w : Fin 11 -> zO := fun i => qC rot (dartAt i)
 have hsum30 : 30 <= ∑ i : Fin 11,zT (w i) := ya w (by simpa[w,dartAt] using hd0D1)
  (fun i => by dsimp only[w];rw[hdart_step];exact yl rot q7 q1 qc hF11 hSp hnoW (hdart_mem i))
  (fun i => by dsimp only[w];rw[hdart_step,hdart_step2];exact yb rot q7 q1 qc hF11 hSp hnoW (hdart_mem i))
  (fun i => by dsimp only[w];rw[hdart_step,hdart_step2,hdart_step3];exact yc rot q7 q1 qc hF11 hSp hnoW (hdart_mem i))
 have hinj : Function.Injective dartAt := fun i j hij => Fin.ext
  (qB rot d₀ (by rw[hd0_11];exact i.2) (by rw[hd0_11];exact j.2) hij)
 have himg : Finset.univ.image dartAt = q2 rot F := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => by
   obtain ⟨i,_,rfl⟩ := _mI.mp hx;exact hdart_mem i) ?_
  rw[Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,zH,hF11]
 have hp1_ge : (3 : ℚ) / 10000 <= ∑ d ∈ q2 rot F,cv rot d.fst * q5 rot d := by
  rw[← himg,Finset.sum_image (fun x _ y _ h => hinj h)]
  have h30Q : (30 : ℚ) / 100000 <= ∑ i : Fin 11,(zT (w i) : ℚ) / 100000 := by
   rw[← Finset.sum_div];have h30' : (30 : ℚ) <= ∑ i : Fin 11,(zT (w i) : ℚ) := by exact_mod_cast hsum30
   linarith
  have hle : ∑ i : Fin 11,(zT (w i) : ℚ) / 100000 <=
    ∑ i : Fin 11,cv rot (dartAt i).fst * q5 rot (dartAt i) :=
   Finset.sum_le_sum fun i _ => (qU rot q7 q1 qc hF11 (hdart_mem i) (hnoW _ (hdart_mem i))).2.2.1
  linarith
 have hp2_nn : 0 <= ∑ v : Fin n,cv rot v * z9 rot v (.face F) :=
  Finset.sum_nonneg fun v _ => (wd rot q7 q1 qA qv qc v hF11).1
 rw[zv];linarith
lemma jD (rot : _P G)
  (qc : _HA rot) (F : qR rot) :
  3 <= q4 rot F /\ q4 rot F <= 41 := by
 obtain ⟨d,rfl⟩ := Quot.exists_rep F
 have hmem : _fz rot d ∈ q0 rot d.fst := (qu rot d.fst _).mpr ⟨d,rfl,rfl⟩
 have hp := qE wq (qc d.fst)
 simp only[_bA,decide_eq_true_eq,List.all_eq_true] at hp
 exact hp.1.2 _ hmem
theorem jX (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) :
  (∀ X : zP rot,X ≠ .dface ->
   0 <= qO rot X /\ ((∃ v : Fin n,z5 rot v X ≠ 0) -> 0 < qO rot X)) /\
  -(2 : ℚ) / 209 <= qO rot .dface := by
 refine ⟨fun X hX => ?_,(wA rot zE qv qc).2.2⟩
 cases X with
 | dface => exact absurd rfl hX
 | ddface =>
  have hb := jo rot q7 q1 qA qv qc
  exact ⟨hb.1,fun h => by linarith [hb.2.1 h]⟩
 | face F =>
  obtain ⟨h3,h41⟩ := jD rot qc F
  set k := q4 rot F
  by_cases hsm : k = 3 \/ k = 4 \/ k = 6 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 12
  .
   have hsm_mem : q4 rot F ∈ [3,4,6,8,9,10,12] := by
    simp only[_lC,_lN,or_false];exact hsm
   have hz := jC rot qc hsm_mem
   exact ⟨by linarith,fun ⟨v,hv⟩ => absurd (jH rot qc hsm_mem v) hv⟩
  .
   by_cases h5 : k = 5
   .
    have hb := y4 rot q7 q1 qc h5
    exact ⟨hb.1,fun h => by linarith [(hb.2 h).1]⟩
   .
    by_cases h7 : k = 7
    .
     have hb := yF rot q7 q1 qc h7
     exact ⟨hb.1,fun h => by linarith [hb.2 h]⟩
    .
     by_cases h11 : k = 11
     .
      have hb := (wX rot q7 q1 qA qv qc h11).1
      exact ⟨by linarith,fun _ => by linarith⟩
     .
      by_cases h13 : k = 13
      .
       have hb := yB rot q7 q1 qc h13
       exact ⟨hb.1,fun h => by linarith [hb.2 h]⟩
      .
       by_cases h19 : k = 19
       .
        have hb := yA rot q7 q1 qc h19
        exact ⟨hb.1,fun h => by linarith [hb.2 h]⟩
       .
        by_cases h4041 : k = 40 \/ k = 41
        .
         have hb := wl rot q7 q1 qA qv qc h4041
         exact ⟨hb.1,fun h => by linarith [hb.2 h]⟩
        .
         have hN : 14 <= k /\ k <= 39 /\ k ≠ 19 := by omega
         have hb := yG rot q7 q1 qA qv qc hN
         exact ⟨hb.1,fun h => by linarith [hb.2 h]⟩
theorem yQ (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) :
  n <= 210 := by
 have hpm := jX rot q7 q1 zE qA qv qc
 have hsum := jk rot zE qc
 have hrest : 0 <= ∑ X ∈ Finset.univ.erase (.dface : zP rot),qO rot X :=
  Finset.sum_nonneg fun X hX => (hpm.1 X (Finset.mem_erase.mp hX).1).1
 have hsplit : ∑ X : zP rot,qO rot X =
   qO rot .dface + ∑ X ∈ Finset.univ.erase (.dface : zP rot),qO rot X :=
  (Finset.add_sum_erase Finset.univ (qO rot) (_mU _)).symm
 have hleQ : (n : ℚ) <= 210 := by linarith [hpm.2]
 exact_mod_cast hleQ
theorem jU (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) (hn : n = 210) :
  ∀ v : Fin n,qT (q0 rot v) = true := by
 have hpm := jX rot q7 q1 zE qA qv qc
 have hsum := jk rot zE qc
 have hrest : 0 <= ∑ X ∈ Finset.univ.erase (.dface : zP rot),qO rot X :=
  Finset.sum_nonneg fun X hX => (hpm.1 X (Finset.mem_erase.mp hX).1).1
 have hsplit : ∑ X : zP rot,qO rot X =
   qO rot .dface + ∑ X ∈ Finset.univ.erase (.dface : zP rot),qO rot X :=
  (Finset.add_sum_erase Finset.univ (qO rot) (_mU _)).symm
 have hdf := wA rot zE qv qc
 set Zset := Finset.univ.filter (fun v : Fin n => qT (q0 rot v) = true)
 have hZeqQ : (Zset.card : ℚ) = 210 := by
  have hnQ : (n : ℚ) = 210 := by exact_mod_cast hn
  have hcf_eq : qO rot .dface = -(2 : ℚ) / 209 := by rw[hnQ] at hsum;norm_num at hsum;linarith [hpm.2]
  have h2 := hdf.2.1;rw[hcf_eq] at h2;linarith
 have hZeq : Zset.card = n := by
  have hZ210 : Zset.card = 210 := by exact_mod_cast hZeqQ
  omega
 have hZuniv : Zset = Finset.univ := Finset.eq_univ_of_card Zset (by rw[Fintype.card_fin];exact hZeq)
 intro v
 have hv : v ∈ Zset := by rw[hZuniv];exact _mU v
 exact (_mF.mp hv).2
lemma wL (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) (hn : n = 209)
  {X : zP rot} (hX : X ≠ .dface) :
  qO rot X < (11 : ℚ) / 1000 := by
 have hpm := jX rot q7 q1 zE qA qv qc
 have hsum := jk rot zE qc
 have hnQ : (n : ℚ) = 209 := by exact_mod_cast hn
 rw[hnQ] at hsum;norm_num at hsum
 have hsplit : ∑ Y : zP rot,qO rot Y =
   qO rot .dface + ∑ Y ∈ Finset.univ.erase (.dface : zP rot),qO rot Y :=
  (Finset.add_sum_erase Finset.univ (qO rot) (_mU _)).symm
 have hle : qO rot X <= ∑ Y ∈ Finset.univ.erase (.dface : zP rot),qO rot Y :=
  Finset.single_le_sum (fun Y hY => (hpm.1 Y (Finset.mem_erase.mp hY).1).1)
   (Finset.mem_erase.mpr ⟨hX,_mU X⟩)
 linarith [hpm.2]
theorem yp (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) (hn : n = 209)
  {F : qR rot} (hF5 : q4 rot F = 5) :
  (∀ d ∈ q2 rot F,jb (q0 rot d.fst) = true) \/
  (∀ d ∈ q2 rot F,qT (q0 rot d.fst) = true) := by
 have hlt11 := fun X hX => wL rot q7 q1 zE qA qv qc hn (X := X) hX
 by_cases hpF : ∃ v : Fin n,z5 rot v (.face F) ≠ 0
 .
  rcases (y4 rot q7 q1 qc hF5).2 hpF |>.2 with h15 | hS5
  . exfalso;linarith [hlt11 (.face F) (by simp)]
  . exact Or.inl hS5
 .
  push Not at hpF
  have hdd := jo rot q7 q1 qA qv qc
  have htri : ∀ d ∈ q2 rot F,
    qT (q0 rot d.fst) = true \/
    q0 rot d.fst = [5,5,9] \/
    (q0 rot d.fst = [3,4,4,5] /\ qf rot d.fst = true) := by
   intro d hdF
   have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
   have h5m : 5 ∈ q0 rot d.fst := (qu rot d.fst 5).mpr ⟨d,rfl,hd5⟩
   have h5p0 : qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5 = 0 := by
    by_contra hne0
    have hp1_pos : 0 < zQ rot d.fst (.face F) := by
     unfold zQ
     have hmem : d ∈ (qd G d.fst).filter (fun e => qy rot e = F) :=
      _mF.mpr ⟨(q6 _ _).mpr rfl,(q3 rot F d).mp hdF⟩
     have hd_pos : 0 < q5 rot d := by
      unfold q5 zk;rw[hd5]
      have : (0 : ℚ) < (qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5 : ℚ) := by
       exact_mod_cast Nat.pos_of_ne_zero hne0
      linarith
     exact lt_of_lt_of_le hd_pos (Finset.single_le_sum (fun e _ => w9 rot e) hmem)
    have : 0 < z5 rot d.fst (.face F) := by unfold z5;linarith [wv rot d.fst (.face F)]
    linarith [hpF d.fst]
   have h208 := qE yy (qc d.fst)
   simp only[decide_eq_true h5m,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    List.all_cons,List.all_nil,Bool.and_true,_bA] at h208
   have h208s : (decide (0 < qN (q0 rot d.fst) (qk rot d.fst) (qf rot d.fst) 5) ||
     decide (0 < zr (q0 rot d.fst)) || qT (q0 rot d.fst) ||
     q0 rot d.fst == [3,5,40] || q0 rot d.fst == [3,5,41] ||
     q0 rot d.fst == [3,3,3,5] || q0 rot d.fst == [3,4,4,5] ||
     q0 rot d.fst == [3,3,3,3,5]) = true := by
    cases qk rot d.fst <;> cases qf rot d.fst <;>
     [exact h208.1.1;exact h208.1.2;exact h208.2.1;exact h208.2.2]
   simp only[h5p0,_bO,decide_eq_true_eq,_bE] at h208s
   rcases h208s with ((((((h0 | hddp) | hdf) | h3540) | h3541) | h3335) | h3445) | h33335
   . omega
   ·
    have hp_dd : z5 rot d.fst .ddface ≠ 0 := by
     have hp1 : 0 < zQ rot d.fst .ddface := by
      unfold zQ wi;have : (0 : ℚ) < (zr (q0 rot d.fst) : ℚ) := by exact_mod_cast hddp
      linarith
     have : 0 < z5 rot d.fst .ddface := by unfold z5;linarith [wv rot d.fst .ddface]
     linarith
    by_cases h559 : q0 rot d.fst = [5,5,9]
    . exact Or.inr (Or.inl h559)
    . exfalso;linarith [hdd.2.2 ⟨d.fst,hp_dd,h5m,h559⟩,hlt11 .ddface (by simp)]
   . exact Or.inl hdf
   ·
    exfalso
    obtain ⟨e,hef,he40⟩ := (qu rot d.fst 40).mp (by rw[h3540];simp)
    have hp40 : z5 rot d.fst (.face (qy rot e)) ≠ 0 := by
     have hp1 : 0 < zQ rot d.fst (.face (qy rot e)) := by
      unfold zQ
      have hmem : e ∈ (qd G d.fst).filter (fun z => qy rot z = qy rot e) :=
       _mF.mpr ⟨(q6 _ _).mpr hef,rfl⟩
      have he_pos : 0 < q5 rot e := by
       unfold q5 zk;rw[hef,h3540,he40];norm_num [qN]
      exact lt_of_lt_of_le he_pos (Finset.single_le_sum (fun z _ => w9 rot z) hmem)
     have : 0 < z5 rot d.fst (.face (qy rot e)) := by
      unfold z5;linarith [wv rot d.fst (.face (qy rot e))]
     linarith
    have h40 := (wl rot q7 q1 qA qv qc
     (Or.inl (by rw[qa];exact he40))).2 ⟨d.fst,hp40⟩
    linarith [hlt11 (.face (qy rot e)) (by simp)]
   ·
    exfalso
    obtain ⟨e,hef,he41⟩ := (qu rot d.fst 41).mp (by rw[h3541];simp)
    have hp41 : z5 rot d.fst (.face (qy rot e)) ≠ 0 := by
     have hp1 : 0 < zQ rot d.fst (.face (qy rot e)) := by
      unfold zQ
      have hmem : e ∈ (qd G d.fst).filter (fun z => qy rot z = qy rot e) :=
       _mF.mpr ⟨(q6 _ _).mpr hef,rfl⟩
      have he_pos : 0 < q5 rot e := by
       unfold q5 zk;rw[hef,h3541,he41];norm_num [qN]
      exact lt_of_lt_of_le he_pos (Finset.single_le_sum (fun z _ => w9 rot z) hmem)
     have : 0 < z5 rot d.fst (.face (qy rot e)) := by
      unfold z5;linarith [wv rot d.fst (.face (qy rot e))]
     linarith
    have h41 := (wl rot q7 q1 qA qv qc
     (Or.inr (by rw[qa];exact he41))).2 ⟨d.fst,hp41⟩
    linarith [hlt11 (.face (qy rot e)) (by simp)]
   ·
    exfalso
    by_cases hsp_ne : (qj rot d.fst).Nonempty
    .
     obtain ⟨F',hF'⟩ := hsp_ne
     have hsz : q4 rot F' = 11 \/ q4 rot F' = 40 \/ q4 rot F' = 41 := by
      unfold qj at hF';rw[if_neg (by simp [qL,h3335]),h3335] at hF'
      dsimp only[zl] at hF';rw[if_pos ⟨rfl,rfl,rfl,rfl⟩] at hF'
      exact (_mF.mp hF').2
     rcases hsz with h11 | h4041
     .
      have h15 := (wX rot q7 q1 qA qv qc h11).2 ⟨d.fst,hF',Or.inl h3335⟩
      linarith [hlt11 (.face F') (by simp)]
     .
      have hp2_ne : z5 rot d.fst (.face F') ≠ 0 := by
       have h2 : z9 rot d.fst (.face F') = 1 := by
        rw[wm rot q7 q1 qA qv (qc d.fst) F',if_pos hF',h3335]
        unfold qW qY;simp [qL]
       unfold z5;linarith [wj rot d.fst (.face F')]
      have h11 := (wl rot q7 q1 qA qv qc h4041).2 ⟨d.fst,hp2_ne⟩
      linarith [hlt11 (.face F') (by simp)]
    .
     have hemp : qj rot d.fst = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsp_ne
     have hp_dd : z5 rot d.fst .ddface ≠ 0 := by
      have h2 : z9 rot d.fst .ddface = 1 := by
       rw[wk rot q7 q1 qA qv (qc d.fst),hemp,h3335]
       unfold z6 z7;simp [qL]
      unfold z5;linarith [wj rot d.fst .ddface]
     linarith [hdd.2.2 ⟨d.fst,hp_dd,h5m,by rw[h3335];decide⟩,hlt11 .ddface (by simp)]
   ·
    cases hsp : qf rot d.fst
    . exfalso;rw[h3445,hsp] at h5p0;simp [qN] at h5p0
    . exact Or.inr (Or.inr ⟨h3445,rfl⟩)
   ·
    exfalso
    by_cases hsp_ne : (qj rot d.fst).Nonempty
    .
     obtain ⟨F',hF'⟩ := hsp_ne
     have hmem_F' : F' ∈ qj rot d.fst := hF'
     unfold qj at hF';rw[if_neg (by simp [qL,h33335]),h33335] at hF'
     dsimp only[w0] at hF';rw[if_pos ⟨rfl,rfl,rfl,rfl,rfl⟩] at hF'
     obtain ⟨p,hp_f,hFp⟩ := _mB.mp hF'
     have hp_eq : p = d := qF rot (by rw[h33335];decide)
      ((q6 _ _).mp (_mF.mp hp_f).1) rfl (_mF.mp hp_f).2 hd5
     rw[hp_eq] at hFp
     have hcase_4041 : (q4 rot F' = 40 \/ q4 rot F' = 41) -> False := fun h4041 => by
      have hp2_ne : z5 rot d.fst (.face F') ≠ 0 := by
       have h2 : z9 rot d.fst (.face F') = 1 := by
        rw[wm rot q7 q1 qA qv (qc d.fst) F',if_pos hmem_F',h33335]
        unfold qW qY;simp [qL]
       unfold z5;linarith [wj rot d.fst (.face F')]
      linarith [(wl rot q7 q1 qA qv qc h4041).2 ⟨d.fst,hp2_ne⟩,
       hlt11 (.face F') (by simp)]
     have hkill_adj : ∀ {e : G.Dart},e ∈ q2 rot F ->
       (_fz rot (rot e) = 3 \/ _fz rot (rot.symm e) = 3) ->
       zp (q0 rot e.fst) = true -> False := by
      intro e heF he3 hA3
      have he5 : _fz rot e = 5 := by rw[← qa,(q3 rot F e).mp heF,hF5]
      have hnot_sp : qf rot e.fst = false := by
       cases hs : qf rot e.fst;· rfl
       exfalso
       obtain ⟨hLe,t₀,p₀,ht0m,hp0m,ht03,hp05,hrot2,_,_,_⟩ := of_decide_eq_true hs
       have hp0_eq : p₀ = e := qF rot (by rw[hLe];decide)
        ((q6 _ _).mp hp0m) rfl hp05 he5
       rw[hp0_eq] at hrot2
       have ht0_eq : t₀ = rot (rot e) := by
        have h4 := (qi rot q1 (by rw[hLe];rfl)).1
        have hcyc : rot (rot (rot (rot t₀))) = t₀ := by
         have h' := (qi rot q1 (by rw[(q6 _ _).mp ht0m,hLe];rfl)).1
         rw[h',qs]
        rw[hrot2] at hcyc;exact hcyc.symm
       have hne_t : ∀ {z : G.Dart},z.fst = e.fst -> _fz rot z = 3 -> z = rot (rot e) := fun hzf hz3 => by
        have := qF rot (by rw[hLe];decide) hzf ((q6 _ _).mp ht0m) hz3 ht03
        rw[this,ht0_eq]
       rcases he3 with h | h
       . exact (qi rot q1 (by rw[hLe];rfl)).2.2.2.1 (hne_t (qx rot q1 e) h).symm
       . exact (qi rot q1 (by rw[hLe];rfl)).2.2.2.2.1 (hne_t (qg rot q1 e) h).symm
      have hLe_or : q0 rot e.fst = [3,4,5] \/ q0 rot e.fst = [3,3,4,5] \/ q0 rot e.fst = [3,4,4,5] := by
       simpa[zp,or_assoc] using hA3
      have hp_pos : 0 < q5 rot e := by
       unfold q5 zk;rw[he5,hnot_sp]
       rcases hLe_or with h | h | h <;> rw[h] <;> norm_num [qN]
      have hp1_pos : 0 < zQ rot e.fst (.face F) := by
       unfold zQ
       exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun z _ => w9 rot z)
        (_mF.mpr ⟨(q6 _ _).mpr rfl,(q3 rot F e).mp heF⟩))
      have : 0 < z5 rot e.fst (.face F) := by unfold z5;linarith [wv rot e.fst (.face F)]
      linarith [hpF e.fst]
     have hd_r3 : _fz rot (rot d) = 3 := by
      have hm : _fz rot (rot d) ∈ q0 rot d.fst := zz rot q1 d
      rw[h33335] at hm;simp at hm
      rcases hm with h | h;· exact h
      .
       exfalso;exact zj rot q7 q1 d
        (qF rot (by rw[h33335];decide) (qx rot q1 d) rfl h hd5)
     have hd_l3 : _fz rot (rot.symm d) = 3 := by
      have hm : _fz rot (rot.symm d) ∈ q0 rot d.fst := z3 rot q1 d
      rw[h33335] at hm;simp at hm
      rcases hm with h | h;· exact h
      .
       exfalso;exact z2 rot q7 q1 d
        (qF rot (by rw[h33335];decide) (qg rot q1 d) rfl h hd5)
     rcases _mV.mp hFp with hL' | hR'
     .
      split_ifs at hL' with hc
      .
       have hF'_eq := _mS.mp hL'
       simp only[_bO,_bA,_bE] at hc
       rcases hc with (⟨hA,_⟩ | h40) | h41
       .
        exact hkill_adj (q9 rot F hdF)
         (Or.inr (by rw[q8,hd_r3]))
         (by rw[qS rot q1];exact hA)
       . exact hcase_4041 (Or.inl (by rw[hF'_eq];exact h40))
       . exact hcase_4041 (Or.inr (by rw[hF'_eq];exact h41))
      . simp at hL'
     .
      split_ifs at hR' with hc
      .
       have hF'_eq := _mS.mp hR'
       simp only[_bO,_bA,_bE] at hc
       rcases hc with (⟨hA,_⟩ | h40) | h41
       .
        exact hkill_adj (qn rot F hdF)
         (Or.inl (by rw[qw,hd_l3]))
         (by rw[ja];exact hA)
       . exact hcase_4041 (Or.inl (by rw[hF'_eq];exact h40))
       . exact hcase_4041 (Or.inr (by rw[hF'_eq];exact h41))
      . simp at hR'
    .
     have hemp : qj rot d.fst = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsp_ne
     have hp_dd : z5 rot d.fst .ddface ≠ 0 := by
      have h2 : z9 rot d.fst .ddface = 1 := by
       rw[wk rot q7 q1 qA qv (qc d.fst),hemp,h33335]
       unfold z6 z7;simp [qL]
      unfold z5;linarith [wj rot d.fst .ddface]
     linarith [hdd.2.2 ⟨d.fst,hp_dd,h5m,by rw[h33335];decide⟩,hlt11 .ddface (by simp)]
  by_cases hEx3445 : ∃ d₀ ∈ q2 rot F,q0 rot d₀.fst = [3,4,4,5] /\ qf rot d₀.fst = true
  .
   left
   obtain ⟨d₀,hd0F,hL0,hsp0⟩ := hEx3445
   have hstep : ∀ d ∈ q2 rot F,(q0 rot d.fst = [3,4,4,5] /\ qf rot d.fst = true) ->
     q0 rot (_fs rot d).fst = [3,4,4,5] /\ qf rot (_fs rot d).fst = true := by
    intro d hdF ⟨hL,hsp⟩
    have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
    obtain ⟨_,t₀,p₀,ht0m,hp0m,ht03,hp05,hrot2,_,_,_⟩ := of_decide_eq_true hsp
    have hp0_eq : p₀ = d := qF rot (by rw[hL];decide)
     ((q6 _ _).mp hp0m) rfl hp05 hd5
    rw[hp0_eq] at hrot2
    have hdeg4 : (q0 rot d.fst).length = 4 := by rw[hL];rfl
    have ht0_eq : t₀ = rot (rot d) := by
     have hcyc : rot (rot (rot (rot t₀))) = t₀ := by
      have h' := (qi rot q1 (by rw[(q6 _ _).mp ht0m,hL];rfl)).1
      rw[h',qs]
     rw[hrot2] at hcyc;exact hcyc.symm
    have hrr3 : _fz rot (rot (rot d)) = 3 := by rw[← ht0_eq];exact ht03
    have hr4 : _fz rot (rot d) = 4 := by
     have hp := (qi rot q1 hdeg4).2.2.2.2.2
     rw[hL,hd5,hrr3] at hp
     have hmem : _fz rot (rot d) ∈ [3,4,4,5] := hp.subset (by simp)
     simp only[_lC,_lN,or_false] at hmem
     rcases hmem with h | h | h | h
     .
      exfalso;exact (qi rot q1 hdeg4).2.2.2.1.symm
       (qF rot (by rw[hL];decide) (qx rot q1 d)
        (by rw[qx rot q1,qx rot q1]) h hrr3)
     . exact h
     . exact h
     .
      exfalso;exact zj rot q7 q1 d
       (qF rot (by rw[hL];decide) (qx rot q1 d) rfl h hd5)
    have hfdF := q9 rot F hdF
    have h4m : 4 ∈ q0 rot (_fs rot d).fst := by
     rw[← hr4,← q8];exact z3 rot q1 _
    rcases htri _ hfdF with hdf | h559 | h34
    .
     exfalso;simp only[qT,_bO,_bE] at hdf
     rcases hdf with h | h <;> (rw[h] at h4m;simp at h4m)
    . exfalso;rw[h559] at h4m;simp at h4m
    . exact h34
   have hall : ∀ k : ℕ,q0 rot ((_fs rot)^[k] d₀).fst = [3,4,4,5] /\
     qf rot ((_fs rot)^[k] d₀).fst = true := by
    intro k;induction k with
    | zero => simpa using ⟨hL0,hsp0⟩
    | succ k ih =>
     have hkF : (_fs rot)^[k] d₀ ∈ q2 rot F := by
      rw[q3];exact (zg rot d₀ k).trans ((q3 rot F d₀).mp hd0F)
     simpa[Function.iterate_succ_apply'] using hstep _ hkF ih
   have hd0_5 : _fz rot d₀ = 5 := by rw[← qa,(q3 rot F d₀).mp hd0F,hF5]
   have himg5 : (Finset.range 5).image (fun k => (_fs rot)^[k] d₀) = q2 rot F := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => by
     obtain ⟨k,_,rfl⟩ := _mI.mp hx
     rw[q3]
     exact (zg rot d₀ k).trans ((q3 rot F d₀).mp hd0F)) ?_
    rw[Finset.card_image_of_injOn (fun i hi j hj hij =>
     qB rot d₀ (by rw[hd0_5];exact _mR.mp hi)
      (by rw[hd0_5];exact _mR.mp hj) hij),
     Finset.card_range,zH,hF5]
   intro d hdF
   rw[← himg5] at hdF
   obtain ⟨k,_,rfl⟩ := _mI.mp hdF
   have hL := (hall k).1;unfold jb;simp [hL]
  ·
   right
   push Not at hEx3445
   have honly : ∀ d ∈ q2 rot F,qT (q0 rot d.fst) = true \/ q0 rot d.fst = [5,5,9] := by
    intro d hdF
    rcases htri d hdF with h | h | ⟨h1,h2⟩
    . exact Or.inl h
    . exact Or.inr h
    . exact absurd h2 (hEx3445 d hdF h1)
   have hno559 : ∀ d ∈ q2 rot F,q0 rot d.fst ≠ [5,5,9] := by
    intro d₀ hd0F h559
    have hstep : ∀ d ∈ q2 rot F,q0 rot d.fst = [5,5,9] ->
      q0 rot (_fs rot d).fst = [5,5,9] := by
     intro d hdF hL
     have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
     have hfdF := q9 rot F hdF
     have hfd5 : _fz rot (_fs rot d) = 5 := by rw[qo,hd5]
     have hr := qe rot q7 q1 hL
     have h59 : _fz rot (rot d) = 5 \/ _fz rot (rot d) = 9 := by
      rcases hr with ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩ | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩ | ⟨h,_⟩ <;> omega
     rcases h59 with h5 | h9
     .
      have hc5 : 2 <= (q0 rot (_fs rot d).fst).count 5 := qX rot rfl
       (qg rot q1 _) (z2 rot q7 q1 _).symm hfd5
       (by rw[q8,h5])
      rcases honly _ hfdF with hdf | h'
      .
       exfalso;simp only[qT,_bO,_bE] at hdf
       rcases hdf with h | h <;> (rw[h] at hc5;simp at hc5)
      . exact h'
     .
      have h9m : 9 ∈ q0 rot (_fs rot d).fst := by
       rw[← h9,← q8];exact z3 rot q1 _
      rcases honly _ hfdF with hdf | h'
      .
       exfalso;simp only[qT,_bO,_bE] at hdf
       rcases hdf with h | h <;> (rw[h] at h9m;simp at h9m)
      . exact h'
    have hd0_5 : _fz rot d₀ = 5 := by rw[← qa,(q3 rot F d₀).mp hd0F,hF5]
    have himg5 : (Finset.range 5).image (fun k => (_fs rot)^[k] d₀) = q2 rot F := by
     refine Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨k,_,rfl⟩ := _mI.mp hx
      rw[q3]
      exact (zg rot d₀ k).trans ((q3 rot F d₀).mp hd0F)) ?_
     rw[Finset.card_image_of_injOn (fun i hi j hj hij =>
      qB rot d₀ (by rw[hd0_5];exact _mR.mp hi)
       (by rw[hd0_5];exact _mR.mp hj) hij),
      Finset.card_range,zH,hF5]
    have hall559_nat : ∀ k : ℕ,q0 rot ((_fs rot)^[k] d₀).fst = [5,5,9] := by
     intro k
     induction k with
     | zero => simpa using h559
     | succ k ih =>
      have hkF : (_fs rot)^[k] d₀ ∈ q2 rot F := by
       rw[q3];exact (zg rot d₀ k).trans ((q3 rot F d₀).mp hd0F)
      simpa[Function.iterate_succ_apply'] using hstep _ hkF ih
    have hall559 : ∀ d ∈ q2 rot F,q0 rot d.fst = [5,5,9] := by
     intro d hdF
     rw[← himg5] at hdF
     obtain ⟨k,_,rfl⟩ := _mI.mp hdF
     exact hall559_nat k
    let P9 : ℕ -> Prop := fun k => k = 9
    have hdisj : ∀ d ∈ q2 rot F,¬(P9 (_fz rot (rot d)) /\ P9 (_fz rot (rot.symm d))) := by
     intro d hdF ⟨h1,h2⟩
     have hc := qt rot q7 q1 d h1 h2
     rw[hall559 d hdF] at hc;simp at hc
    have hfilt_eq : (q2 rot F).filter (fun d => P9 (_fz rot (rot d)) \/ P9 (_fz rot (rot.symm d))) =
      q2 rot F := by
     ext d;simp only[_mF,and_iff_left_iff_imp];intro hdF
     have hd5 : _fz rot d = 5 := by rw[← qa,(q3 rot F d).mp hdF,hF5]
     have hr := qe rot q7 q1 (hall559 d hdF)
     rcases hr with ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨h,_⟩
     . right;exact h2
     . left;exact h1
     . right;exact h2
     . left;exact h1
     . omega
    have heven := zi rot F P9 hdisj
    rw[hfilt_eq,zH,hF5] at heven;omega
   intro d hdF
   exact (honly d hdF).resolve_right (hno559 d hdF)
theorem yN (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) (hn : n = 209)
  {d : G.Dart} (hL0 : q0 rot d.fst = [3,3,5,7])
  (hd3 : _fz rot d = 3)
  (hside : (_fz rot (rot d) = 5 /\ _fz rot (rot.symm d) = 7) \/
       (_fz rot (rot d) = 7 /\ _fz rot (rot.symm d) = 5)) :
  let d₁ := _fs rot d
  let d₂ := _fs rot d₁
  let t' := _fs rot (rot d₁)
  q0 rot d₁.fst = [3,3,5,7] /\
  _fz rot (rot d₁) = 3 /\
  q0 rot d₂.fst = [3,3,5,7] /\
  q0 rot t'.fst = [3,3,5,7] := by
 intro d₁ d₂ t'
 have hlt11 := fun X hX => wL rot q7 q1 zE qA qv qc hn (X := X) hX
 have hd1_3 : _fz rot d₁ = 3 := by rw[qo,hd3]
 have hd2_3 : _fz rot d₂ = 3 := by rw[qo,hd1_3]
 have hfd2 : _fs rot d₂ = d := by
  have hcyc := qq rot d;rw[hd3] at hcyc
  simpa[d₁,d₂,Function.iterate_succ_apply'] using hcyc
 have hd2_r : _fz rot (rot d₂) = _fz rot (rot.symm d) := by
  rw[← q8,hfd2]
 have hd1_l : _fz rot (rot.symm d₁) = _fz rot (rot d) := q8 rot d
 have hdface_of_same_5gon : ∀ {x y : G.Dart},qy rot x = qy rot y -> _fz rot x = 5 ->
   qT (q0 rot x.fst) = true -> qT (q0 rot y.fst) = true := by
  intro x y hxy hx5 hxdf
  have hF5 : q4 rot (qy rot x) = 5 := hx5
  rcases yp rot q7 q1 zE qA qv qc hn hF5 with hS5 | hDF
  .
   exfalso
   have hxS := hS5 x ((q3 rot _ x).mpr rfl)
   simp only[qT,_bO,_bE] at hxdf
   rcases hxdf with h | h <;> (rw[h] at hxS;simp [jb,zb] at hxS)
  . exact hDF y ((q3 rot _ y).mpr hxy.symm)
 have hdd_term_le : ∀ w : Fin n,cv rot w * z5 rot w .ddface <= qO rot .ddface := by
  intro w
  unfold qO
  refine Finset.single_le_sum (f := fun u : Fin n => cv rot u * z5 rot u .ddface)
   (fun u _ => ?_) (_mU w)
  have hp_nn : 0 <= z5 rot u .ddface := yo rot u .ddface
  by_cases hsum0 : zr (q0 rot u) + z7 (q0 rot u) (qf rot u) = 0
  .
   have hp0 : z5 rot u .ddface = 0 := by
    have h1 : zr (q0 rot u) = 0 := by omega
    have h2 : z7 (q0 rot u) (qf rot u) = 0 := by omega
    have hle := ww rot q7 q1 qA qv (qc u)
    have hnn2 : 0 <= ((qj rot u).card : ℚ) * qW (q0 rot u) (qf rot u) := by
     unfold qW;positivity
    unfold z5 zQ wi;rw[wk rot q7 q1 qA qv (qc u),h1]
    unfold z6 at hle ⊢;rw[h2] at hle ⊢
    simp only[Nat.cast_zero,zero_div,zero_add,zero_sub] at hle ⊢;linarith
   rw[hp0,mul_zero]
  .
   have hdd := qE jj (qc u)
   simp only[List.all_cons,List.all_nil,Bool.and_true,_bA] at hdd
   set L := q0 rot u
   set s := qf rot u
   have hdds : (if zr L + z7 L s == 0 then true
     else qp L 1 1 0 1 &&
      qp L (zG L s : ℤ) 84 6 10000 &&
      (!(5 ∈ L && L != [5,5,9]) || qp L (zG L s : ℤ) 84 15 1000)) = true := by
    cases hs : s <;> simp_all
   have hne0 : (zr L + z7 L s == 0) = false := beq_eq_false_iff_ne.mpr hsum0
   rw[hne0] at hdds
   simp only[Bool.false_eq_true,↓reduceIte,_bA] at hdds
   have hcv0 : (0 : ℚ) <= cv rot u := by
    simpa using ql rot u (qc u) (by omega) (by omega) hdds.1.1
   exact mul_nonneg hcv0 hp_nn
 have hkill_337 : ∀ {v : Fin n},2 <= (q0 rot v).count 3 -> 1 <= (q0 rot v).count 7 ->
   q0 rot v = [3,3,5,7] := by
  intro v hc3 hc7
  rcases (qI (qc v)).2.2.2.2.2.2.2.2.1 hc3 hc7 with h337 | h3337 | h3347 | h3357
  .
   exfalso
   have hp1 : zQ rot v .ddface = 1 := by unfold zQ wi zr;rw[h337];norm_num
   have hcv : (11 : ℚ) / 1000 <= cv rot v := by
    unfold cv;rw[zD,h337];norm_num [zY]
   have hterm : (11 : ℚ) / 1000 <= cv rot v * z5 rot v .ddface := by
    have hge1 : 1 <= z5 rot v .ddface := by unfold z5;linarith [wv rot v .ddface]
    nlinarith
   linarith [hdd_term_le v,hlt11 .ddface (by simp)]
  .
   exfalso
   by_cases hsp : (qj rot v).Nonempty
   .
    obtain ⟨F₃,hF₃⟩ := hsp
    have hsz : q4 rot F₃ = 11 \/ q4 rot F₃ = 40 \/ q4 rot F₃ = 41 := by
     unfold qj at hF₃;rw[if_neg (by simp [qL,h3337]),h3337] at hF₃
     dsimp only[zl] at hF₃
     rw[if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl,rfl,by omega,by omega⟩] at hF₃
     exact (_mF.mp hF₃).2
    rcases hsz with h11 | h4041
    .
     linarith [(wX rot q7 q1 qA qv qc h11).2 ⟨v,hF₃,Or.inr (Or.inl h3337)⟩,
      hlt11 (.face F₃) (by simp)]
    .
     have hp_ne : z5 rot v (.face F₃) ≠ 0 := by
      have h2 : z9 rot v (.face F₃) = 1 := by
       rw[wm rot q7 q1 qA qv (qc v) F₃,if_pos hF₃,h3337]
       unfold qW qY;simp [qL]
      unfold z5;linarith [wj rot v (.face F₃)]
     linarith [(wl rot q7 q1 qA qv qc h4041).2 ⟨v,hp_ne⟩,
      hlt11 (.face F₃) (by simp)]
   .
    have hemp : qj rot v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsp
    have h2 : z9 rot v .ddface = 1 := by
     rw[wk rot q7 q1 qA qv (qc v),hemp,h3337]
     unfold z6 z7;simp [qL]
    have hcv : (11 : ℚ) / 1000 <= cv rot v := by
     unfold cv;rw[zD,h3337];norm_num [zY]
    have hterm : (11 : ℚ) / 1000 <= cv rot v * z5 rot v .ddface := by
     have hge1 : 1 <= z5 rot v .ddface := by unfold z5;linarith [wj rot v .ddface]
     nlinarith
    linarith [hdd_term_le v,hlt11 .ddface (by simp)]
  .
   exfalso
   by_cases hsp : (qj rot v).Nonempty
   .
    obtain ⟨F₃,hF₃⟩ := hsp
    have h11 : q4 rot F₃ = 11 := by
     unfold qj at hF₃;rw[if_neg (by simp [qL,h3347]),h3347] at hF₃
     dsimp only[zl] at hF₃
     rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos ⟨rfl,rfl,rfl,Or.inr rfl⟩] at hF₃
     exact (_mF.mp hF₃).2
    linarith [(wX rot q7 q1 qA qv qc h11).2 ⟨v,hF₃,Or.inr (Or.inr h3347)⟩,
     hlt11 (.face F₃) (by simp)]
   .
    have hemp : qj rot v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsp
    have h2 : z9 rot v .ddface = 3 / 4 := by
     rw[wk rot q7 q1 qA qv (qc v),hemp,h3347]
     unfold z6 z7;simp [qL];norm_num
    have hcv : (49 : ℚ) / 1000 <= cv rot v := by
     unfold cv;rw[zD,h3347];norm_num [zY]
    have hterm : (11 : ℚ) / 1000 <= cv rot v * z5 rot v .ddface := by
     have hge : (3 : ℚ) / 4 <= z5 rot v .ddface := by unfold z5;linarith [wj rot v .ddface]
     nlinarith
    linarith [hdd_term_le v,hlt11 .ddface (by simp)]
  . exact h3357
 have hkill_377 : ∀ {x : G.Dart},q0 rot x.fst = [3,7,7] -> _fz rot x = 3 ->
   q4 rot (qM rot x) = 5 -> False := by
  intro x hLx hx3 hx5
  have hemp : qj rot x.fst = ∅ := by
   unfold qj;rw[if_neg (by simp [qL,hLx]),hLx]
   dsimp only[zo]
   rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos ⟨rfl,by omega,by omega,by omega⟩]
   ext F';simp only[_mF,_mI,Finset.notMem_empty,iff_false,not_and]
   rintro ⟨e,he,rfl⟩ hsz
   have he_eq : e = x := qF rot (by rw[hLx];decide)
    ((q6 _ _).mp he.1) rfl he.2 hx3
   rw[he_eq,hx5] at hsz;omega
  have h2 : z9 rot x.fst .ddface = 1 := by
   rw[wk rot q7 q1 qA qv (qc x.fst),hemp,hLx]
   unfold z6 z7;simp [qL]
  have hcv : (11 : ℚ) / 1000 <= cv rot x.fst := by
   unfold cv;rw[zD,hLx];norm_num [zY]
  have hterm : (11 : ℚ) / 1000 <= cv rot x.fst * z5 rot x.fst .ddface := by
   have hge1 : 1 <= z5 rot x.fst .ddface := by unfold z5;linarith [wj rot x.fst .ddface]
   nlinarith
  linarith [hdd_term_le x.fst,hlt11 .ddface (by simp)]
 rcases hside with ⟨hr5,hl7⟩ | ⟨hr7,hl5⟩
 ·
  have hd1_df : qT (q0 rot d₁.fst) = true := by
   have h1 := hdface_of_same_5gon (zA rot d) hr5
    (by rw[qx rot q1];simp [qT,hL0])
   have hfst : d.symm.fst = d₁.fst := (qS rot q1 d).symm
   rwa[hfst] at h1
  have hL1 : q0 rot d₁.fst = [3,3,5,7] := by
   simp only[qT,_bO,_bE] at hd1_df
   rcases hd1_df with h | h
   .
    exfalso;have h3m : 3 ∈ q0 rot d₁.fst := (qu rot _ _).mpr ⟨d₁,rfl,hd1_3⟩
    rw[h] at h3m;simp at h3m
   . exact h
  have hd1_l5 : _fz rot (rot.symm d₁) = 5 := by rw[hd1_l,hr5]
  have hd2_r7 : _fz rot (rot d₂) = 7 := by rw[hd2_r,hl7]
  have hd1_r3 : _fz rot (rot d₁) = 3 := by
   have hp := (qi rot q1 (by rw[hL1];rfl)).2.2.2.2.2
   rw[hL1,hd1_3,hd1_l5] at hp
   have hm : _fz rot (rot d₁) ∈ [3,3,5,7] := hp.subset (by simp)
   simp only[_lC,_lN,or_false] at hm
   rcases hm with h | h | h | h
   . exact h
   . exact h
   .
    exfalso
    have hc5 := qt rot q7 q1 d₁ h hd1_l5
    rw[hL1] at hc5;simp at hc5
   .
    exfalso
    have hd2_l7 : _fz rot (rot.symm d₂) = 7 := by rw[q8,h]
    have hL2 := (qI (qc d₂.fst)).2.2.2.2.2.2.2.2.2
     (qb rot rfl hd2_3) (qt rot q7 q1 d₂ hd2_r7 hd2_l7)
    exact hkill_377 hL2 hd2_3 (by unfold qM;rw[hfd2,qa,← qh,hr5])
  have hd2_l3 : _fz rot (rot.symm d₂) = 3 := by rw[q8,hd1_r3]
  have hL2 : q0 rot d₂.fst = [3,3,5,7] := hkill_337
   (qX rot rfl (qg rot q1 d₂) (z2 rot q7 q1 d₂).symm hd2_3 hd2_l3)
   (qb rot (qx rot q1 d₂) hd2_r7)
  have hd2_rr5 : _fz rot (rot (rot d₂)) = 5 := by
   have hp := (qi rot q1 (by rw[hL2];rfl)).2.2.2.2.2
   rw[hL2,hd2_3,hd2_r7,hd2_l3] at hp
   have hs := hp.sum_eq;simp at hs;omega
  have htri := zZ rot (F := qy rot d) ((q3 rot _ d₁).mpr (zX rot d)) hd1_r3
  have ht'_3 : _fz rot t' = 3 := htri.1
  have ht'_r5 : _fz rot (rot t') = 5 := by
   rw[htri.2.2.2.2.2.2.2.2,(qi rot q1 (by rw[hL2];rfl)).2.1,hd2_rr5]
  have ht'_df : qT (q0 rot t'.fst) = true := by
   have ht's_fst : t'.symm.fst = d₂.fst := by
    rw[htri.2.2.2.2.2.2.1,qg rot q1,qg rot q1]
   have ht's_5 : _fz rot t'.symm = 5 := by rw[← qh,ht'_r5]
   have h2 := hdface_of_same_5gon (zA rot t').symm ht's_5 (by rw[ht's_fst];simp [qT,hL2])
   rwa[qx rot q1] at h2
  have hLt' : q0 rot t'.fst = [3,3,5,7] := by
   simp only[qT,_bO,_bE] at ht'_df
   rcases ht'_df with h | h
   .
    exfalso;have h3m : 3 ∈ q0 rot t'.fst := (qu rot _ _).mpr ⟨t',rfl,ht'_3⟩
    rw[h] at h3m;simp at h3m
   . exact h
  exact ⟨hL1,hd1_r3,hL2,hLt'⟩
 ·
  have hd2_r5 : _fz rot (rot d₂) = 5 := by rw[hd2_r,hl5]
  have hd1_l7 : _fz rot (rot.symm d₁) = 7 := by rw[hd1_l,hr7]
  have hd2_df : qT (q0 rot d₂.fst) = true := by
   have hd2s_5 : _fz rot d₂.symm = 5 := by rw[← qh,hd2_r5]
   have hd2s_fst : d₂.symm.fst = d.fst := by
    have := qS rot q1 d₂;rw[hfd2] at this;exact this.symm
   have h1 := hdface_of_same_5gon (zA rot d₂).symm hd2s_5 (by rw[hd2s_fst];simp [qT,hL0])
   rwa[qx rot q1] at h1
  have hL2 : q0 rot d₂.fst = [3,3,5,7] := by
   simp only[qT,_bO,_bE] at hd2_df
   rcases hd2_df with h | h
   .
    exfalso;have h3m : 3 ∈ q0 rot d₂.fst := (qu rot _ _).mpr ⟨d₂,rfl,hd2_3⟩
    rw[h] at h3m;simp at h3m
   . exact h
  have hd2_l3 : _fz rot (rot.symm d₂) = 3 := by
   have hp := (qi rot q1 (by rw[hL2];rfl)).2.2.2.2.2
   rw[hL2,hd2_3,hd2_r5] at hp
   have hm : _fz rot (rot.symm d₂) ∈ [3,3,5,7] := hp.subset (by simp)
   simp only[_lC,_lN,or_false] at hm
   rcases hm with h | h | h | h
   . exact h
   . exact h
   .
    exfalso
    have hc5 := qt rot q7 q1 d₂ hd2_r5 h
    rw[hL2] at hc5;simp at hc5
   .
    exfalso
    have hd1_r7 : _fz rot (rot d₁) = 7 := by rw[← q8];exact h
    have hL1 := (qI (qc d₁.fst)).2.2.2.2.2.2.2.2.2
     (qb rot rfl hd1_3) (qt rot q7 q1 d₁ hd1_r7 hd1_l7)
    exact hkill_377 hL1 hd1_3 (by unfold qM;rw[qa,← qh,hd2_r5])
  have hd1_r3 : _fz rot (rot d₁) = 3 := by rw[← q8];exact hd2_l3
  have hL1 : q0 rot d₁.fst = [3,3,5,7] := hkill_337
   (qX rot rfl (qx rot q1 d₁) (zj rot q7 q1 d₁).symm hd1_3 hd1_r3)
   (qb rot (qg rot q1 d₁) hd1_l7)
  have hd1_rr5 : _fz rot (rot (rot d₁)) = 5 := by
   have hp := (qi rot q1 (by rw[hL1];rfl)).2.2.2.2.2
   rw[hL1,hd1_3,hd1_r3,hd1_l7] at hp
   have hs := hp.sum_eq;simp at hs;omega
  have htri := zZ rot (F := qy rot d) ((q3 rot _ d₁).mpr (zX rot d)) hd1_r3
  have ht'_3 : _fz rot t' = 3 := htri.1
  have ht'_l5 : _fz rot (rot.symm t') = 5 := by rw[htri.2.2.2.2.2.1,hd1_rr5]
  have ht'_df : qT (q0 rot t'.fst) = true := by
   have h1 := hdface_of_same_5gon htri.2.2.2.2.1.symm hd1_rr5 (by rw[qx rot q1,qx rot q1];simp [qT,hL1])
   rwa[qg rot q1] at h1
  have hLt' : q0 rot t'.fst = [3,3,5,7] := by
   simp only[qT,_bO,_bE] at ht'_df
   rcases ht'_df with h | h
   .
    exfalso;have h3m : 3 ∈ q0 rot t'.fst := (qu rot _ _).mpr ⟨t',rfl,ht'_3⟩
    rw[h] at h3m;simp at h3m
   . exact h
  exact ⟨hL1,hd1_r3,hL2,hLt'⟩
theorem jL (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (qR rot) = Nat.card G.edgeSet + 2)
  (qA : _HF rot)
  (qv : _HP rot)
  (qc : _HA rot) (hn : n = 209) :
  ∃ v : Fin n,qT (q0 rot v) = true := by
 by_contra hnone
 push Not at hnone
 have hpm := jX rot q7 q1 zE qA qv qc
 have hsum := jk rot zE qc
 have hnQ : (n : ℚ) = 209 := by exact_mod_cast hn
 rw[hnQ] at hsum;norm_num at hsum
 have hdf := wA rot zE qv qc
 have hZ0 : (Finset.univ.filter (fun v : Fin n => qT (q0 rot v) = true)).card = 0 := by
  rw[Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro v _;exact hnone v
 have hcd0 : qO rot .dface = 0 := by
  have h2 := hdf.2.1;rw[hZ0] at h2;norm_num at h2;exact h2
 have hsplit : ∑ X : zP rot,qO rot X =
   qO rot .dface + ∑ X ∈ Finset.univ.erase (.dface : zP rot),qO rot X :=
  (Finset.add_sum_erase Finset.univ (qO rot) (_mU _)).symm
 have hrest0 : ∑ X ∈ Finset.univ.erase (.dface : zP rot),qO rot X = 0 := by linarith
 have hall0 : ∀ X : zP rot,X ≠ .dface -> qO rot X = 0 := by
  intro X hX
  have hle : qO rot X <= ∑ Y ∈ Finset.univ.erase (.dface : zP rot),qO rot Y :=
   Finset.single_le_sum (fun Y hY => (hpm.1 Y (Finset.mem_erase.mp hY).1).1)
    (Finset.mem_erase.mpr ⟨hX,_mU X⟩)
  linarith [(hpm.1 X hX).1]
 have hpair0 : ∀ (v : Fin n) (X : zP rot),z5 rot v X = 0 := by
  intro v X
  by_cases hX : X = .dface
  .
   subst hX
   have hp2 : z9 rot v .dface = 0 := by unfold z9;split_ifs <;> rfl
   have hnv : qT (q0 rot v) = false := Bool.eq_false_iff.mpr (hnone v)
   unfold z5 zQ wO j4;rw[hp2,hnv];norm_num
  .
   by_contra hne
   linarith [(hpm.1 X hX).2 ⟨v,hne⟩,hall0 X hX]
 let v₀ : Fin n := ⟨0,by omega⟩
 have h1 := jW rot (qc v₀)
 simp [hpair0 v₀] at h1
end OnGraph
end DischargingStep4
section H2GluePure
lemma js :
  zJ (fun L =>
   decide ((zV L * 105 = zt L /\ 5 ∈ L) ↔ qT L = true) &&
   decide ((zV L * 105 = zt L /\ L.length = 4) ↔ L = [3,3,5,7])) = true := by
 decide
end H2GluePure
section H2Glue
open Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}
lemma jY (rot : _P G)
  (qc : _HA rot) (v : Fin n) :
  curvature rot v = 1 / 105 ↔ zV (q0 rot v) * 105 = zt (q0 rot v) := by
 have hp := qE wq (qc v)
 simp only[_bA,decide_eq_true_eq,List.all_eq_true] at hp
 have hpos_k : ∀ k ∈ q0 rot v,0 < k := fun k hk => by have := hp.1.2 k hk;omega
 have hden_pos : (0 : ℤ) < zt (q0 rot v) := jq _ hp.1.1 hpos_k
 have hdenQ : (zt (q0 rot v) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
 rw[zD,wI _ hp.1.1 hpos_k]
 constructor
 .
  intro h
  have hQ : (zV (q0 rot v) : ℚ) * 105 = (zt (q0 rot v) : ℚ) := by
   field_simp at h;linarith
  exact_mod_cast hQ
 .
  intro h
  have hQ : (zV (q0 rot v) : ℚ) * 105 = (zt (q0 rot v) : ℚ) := by exact_mod_cast h
  field_simp;linarith
lemma wp (rot : _P G)
  (qc : _HA rot) (v : Fin n) :
  (curvature rot v = 1 / 105 /\ ∃ d : G.Dart,d.fst = v /\ _fz rot d = 5) ↔
   qT (q0 rot v) = true := by
 have h := qE js (qc v)
 simp only[_bA,decide_eq_true_eq] at h
 rw[jY rot qc v,← h.1]
 constructor
 .
  rintro ⟨hc,d,hdv,hd5⟩
  exact ⟨hc,(qu rot v 5).mpr ⟨d,hdv,hd5⟩⟩
 .
  rintro ⟨hc,h5⟩
  obtain ⟨d,hdv,hd5⟩ := (qu rot v 5).mp h5
  exact ⟨hc,d,hdv,hd5⟩
lemma w7 (rot : _P G)
  (qc : _HA rot) (v : Fin n) :
  (curvature rot v = 1 / 105 /\ Nat.card (G.neighborSet v) = 4) ↔
   q0 rot v = [3,3,5,7] := by
 have h := qE js (qc v)
 simp only[_bA,decide_eq_true_eq] at h
 rw[jY rot qc v,← zq rot v]
 exact h.2
theorem h2_main (rot : _P G)
  (q7 : _D3 G)
  (q1 : _HR rot)
  (zE : n + Nat.card (Quot (_fs rot).SameCycle) = Nat.card G.edgeSet + 2)
  (hfb : ∀ d : G.Dart,3 <= _fz rot d /\ _fz rot d <= 41)
  (qv : _HP rot) :
  n <= 210 /\
  (n = 210 -> ∀ v,curvature rot v = 1 / 105 /\ ∃ d : G.Dart,d.fst = v /\ _fz rot d = 5) /\
  (n = 209 ->
   (∃ v,curvature rot v = 1 / 105 /\ ∃ d : G.Dart,d.fst = v /\ _fz rot d = 5) /\
   (∀ d e : G.Dart,_fz rot d = 5 -> (_fs rot).SameCycle d e ->
    curvature rot d.fst = 1 / 105 -> curvature rot e.fst = 1 / 105) /\
   (∀ d : G.Dart,curvature rot d.fst = 1 / 105 -> Nat.card (G.neighborSet d.fst) = 4 ->
    _fz rot d = 3 ->
    ((_fz rot (rot d) = 5 /\ _fz rot (rot.symm d) = 7) \/
     (_fz rot (rot d) = 7 /\ _fz rot (rot.symm d) = 5)) ->
    let d₁ := _fs rot d
    let d₂ := _fs rot d₁
    let t' := _fs rot (rot d₁)
    curvature rot d₁.fst = 1 / 105 /\ Nat.card (G.neighborSet d₁.fst) = 4 /\
    _fz rot (rot d₁) = 3 /\
    curvature rot d₂.fst = 1 / 105 /\ Nat.card (G.neighborSet d₂.fst) = 4 /\
    curvature rot t'.fst = 1 / 105 /\ Nat.card (G.neighborSet t'.fst) = 4)) := by
 have qA : ∀ d : G.Dart,3 <= _fz rot d := fun d => (hfb d).1
 have h41 : ∀ d : G.Dart,_fz rot d <= 41 := fun d => (hfb d).2
 have qc : ∀ v : Fin n,q0 rot v ∈ qr :=
  jP rot q7 qA h41 qv
 refine ⟨yQ rot q7 q1 zE qA qv qc,?_,?_⟩
 .
  intro hn v
  exact (wp rot qc v).mpr
   (jU rot q7 q1 zE qA qv qc hn v)
 .
  intro hn
  refine ⟨?_,?_,?_⟩
  .
   obtain ⟨v,hv⟩ := jL rot q7 q1 zE qA qv qc hn
   exact ⟨v,(wp rot qc v).mpr hv⟩
  .
   intro d e hd5 hsc hcd
   have hdeF : qy rot d = qy rot e := (wF rot d e).mpr hsc
   have hF5 : q4 rot (qy rot d) = 5 := hd5
   have hdf_d : qT (q0 rot d.fst) = true :=
    (wp rot qc d.fst).mp ⟨hcd,d,rfl,hd5⟩
   rcases yp rot q7 q1 zE qA qv qc hn hF5 with hS5 | hDF
   .
    exfalso
    have hdS := hS5 d ((q3 rot _ d).mpr rfl)
    simp only[qT,_bO,_bE] at hdf_d
    rcases hdf_d with h | h <;> (rw[h] at hdS;simp [jb,zb] at hdS)
   .
    exact ((wp rot qc e.fst).mpr
     (hDF e ((q3 rot _ e).mpr hdeF.symm))).1
  .
   intro d hcd hdeg4 hd3 hside
   have hL0 : q0 rot d.fst = [3,3,5,7] :=
    (w7 rot qc d.fst).mp ⟨hcd,hdeg4⟩
   have hred := yN rot q7 q1 zE qA qv qc hn hL0 hd3 hside
   dsimp only at hred ⊢
   have h1 := (w7 rot qc _).mpr hred.1
   have h2 := (w7 rot qc _).mpr hred.2.2.1
   have h3 := (w7 rot qc _).mpr hred.2.2.2
   exact ⟨h1.1,h1.2,hred.2.1,h2.1,h2.2,h3.1,h3.2⟩
end H2Glue

end PCCBound

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1.H2 :=
  fun _ _ rot hdeg3 hrot heuler hfb hpos => PCCBound.h2_main rot hdeg3 hrot heuler hfb hpos
