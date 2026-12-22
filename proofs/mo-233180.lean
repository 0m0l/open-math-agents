import OMAStatements.S_mo_233180
import Mathlib

open OMA.S_mo_233180
open Finset

namespace OMA.P_mo_233180

instance (A : AbGrp) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  sub := A.sub
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  sub_eq_add_neg := by intros; rfl
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm x A.zero).trans (A.zero_add x)
  neg_add_cancel := A.neg_add

@[simp] theorem add_def (A : AbGrp) (x y : A.carrier) : A.add x y = x + y := rfl
@[simp] theorem zero_def (A : AbGrp) : A.zero = (0 : A.carrier) := rfl
@[simp] theorem neg_def (A : AbGrp) (x : A.carrier) : A.neg x = -x := rfl
@[simp] theorem sub_def (A : AbGrp) (x y : A.carrier) : A.sub x y = x - y := rfl

def homOf {A B : AbGrp} (f : A.carrier → B.carrier)
    (h : ∀ x y, f (x + y) = f x + f y) : A.carrier →+ B.carrier where
  toFun := f
  map_add' := h
  map_zero' := by
    have hh := h 0 0
    rw [add_zero] at hh
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← hh, add_zero])

def action {G : Grp} (A : GMod G) (g : G.carrier) : A.ab.carrier →+ A.ab.carrier :=
  homOf (A.act g) (A.act_add g)

theorem idx_val {n : Nat} (m : Fin (n+1)) (i : Fin n) :
    (faceIdx m i).val = if i.val < m.val then i.val else i.val+1 := by
  unfold faceIdx
  split <;> rfl


theorem idx_comp {n : Nat} (i : Fin (n+2)) (j : Fin (n+3)) (h : i.val < j.val)
    (k : Fin (n+1)) :
    faceIdx j (faceIdx i k) =
      faceIdx i.castSucc (faceIdx ⟨j.val-1, by omega⟩ k) := by
  apply Fin.ext
  simp only [idx_val, Fin.val_castSucc]
  split_ifs <;> omega

theorem face_comp {G : TwoGroup} {n : Nat} (i : Fin (n+2)) (j : Fin (n+3))
    (h : i.val < j.val) (σ : BGSimplex G (n+2)) :
    faceMap i (faceMap j σ) = faceMap ⟨j.val-1, by omega⟩ (faceMap i.castSucc σ) := by
  cases σ
  simp only [faceMap, idx_comp i j h]

theorem sum_eq (A : AbGrp) (n : Nat) (f : Fin n → A.carrier) :
    A.finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [AbGrp.finSum]
  | succ n ih =>
    rw [AbGrp.finSum, ih, Fin.sum_univ_castSucc]
    rfl

theorem alt_eq (A : AbGrp) (n : Nat) (x : A.carrier) :
    A.altSign n x = (-1 : ℤ)^n • x := by
  simp [AbGrp.altSign, neg_one_pow_eq_ite, Nat.even_iff]

def coface {G : TwoGroup} (A : GMod G.pi1) {d : Nat} (i : Fin (d+2)) :
    (BGSimplex G d → A.ab.carrier) →+ (BGSimplex G (d+1) → A.ab.carrier) where
  toFun ω σ := if i = 0 then A.act (σ.edge 0 1) (ω (faceMap i σ)) else ω (faceMap i σ)
  map_zero' := by
    funext σ
    by_cases hi : i = 0
    · simp only [hi, if_true, Pi.zero_apply]
      exact (action A (σ.edge 0 1)).map_zero
    · simp [hi]
  map_add' x y := by
    funext σ
    by_cases hi : i = 0
    · simpa only [hi, if_true, Pi.add_apply, add_def] using A.act_add (σ.edge 0 1) (x (faceMap i σ)) (y (faceMap i σ))
    · simp [hi]

theorem delta_eq {G : TwoGroup} (A : GMod G.pi1) {d : Nat}
    (ω : BGSimplex G d → A.ab.carrier) :
    coboundary A ω = ∑ i : Fin (d+2), (-1 : ℤ)^i.val • coface A i ω := by
  funext σ
  rw [Finset.sum_apply, Fin.sum_univ_succ]
  simp [coboundary, sum_eq, alt_eq, coface, Fin.succ_ne_zero]

theorem coface_apply {G : TwoGroup} (A : GMod G.pi1) {d : Nat} (i : Fin (d+2))
    (ω : BGSimplex G d → A.ab.carrier) (σ : BGSimplex G (d+1)) :
    coface A i ω σ = if i = 0 then A.act (σ.edge 0 1) (ω (faceMap i σ)) else ω (faceMap i σ) := rfl


theorem cof_comp {G : TwoGroup} (A : GMod G.pi1) {d : Nat}
    (i : Fin (d+2)) (j : Fin (d+3)) (h : i.val < j.val)
    (ω : BGSimplex G d → A.ab.carrier) (σ : BGSimplex G (d+2)) :
    coface A j (coface A i ω) σ =
      coface A i.castSucc (coface A ⟨j.val-1, by omega⟩ ω) σ := by
  have hj : j ≠ 0 := by intro e; subst j; simp at h
  have hf := face_comp i j h σ
  have hcast : i.castSucc = 0 ↔ i = 0 := by
    constructor
    · intro e; apply Fin.ext; exact congrArg (fun k : Fin (d+3) => k.val) e
    · rintro rfl; rfl
  by_cases hi : i = 0
  · subst i
    have hcast0 := hcast.mpr rfl
    have hjpos : 0 < j.val := by simpa using h
    have hm : 2 % (d+2+1) = 2 := Nat.mod_eq_of_lt (by omega)
    have e0 : faceIdx j 0 = 0 := by
      apply Fin.ext
      simp [idx_val, show 0 < j.val by simpa using h]
    by_cases hj1 : j.val = 1
    · have hp : (⟨j.val-1, by omega⟩ : Fin (d+2)) = 0 := by apply Fin.ext; simp [hj1]
      have e1 : faceIdx j 1 = 2 := by apply Fin.ext; simp [idx_val, hj1, hm]
      have ez0 : faceIdx (0 : Fin (d+3)) 0 = 1 := by apply Fin.ext; simp [idx_val]
      have ez1 : faceIdx (0 : Fin (d+3)) 1 = 2 := by apply Fin.ext; simp [idx_val, hm]
      simp only [coface_apply, hj, if_false, if_true, hcast0, hp, hf]
      change A.act (σ.edge (faceIdx j 0) (faceIdx j 1)) _ =
        A.act (σ.edge 0 1) (A.act (σ.edge (faceIdx 0 0) (faceIdx 0 1)) _)
      rw [e0,e1,ez0,ez1,← A.act_mul]
      rw [σ.edge_cocycle 0 1 2 (by simp) (by simp [hm])]
    · have hp : (⟨j.val-1, by omega⟩ : Fin (d+2)) ≠ 0 := by intro e; have := congrArg Fin.val e; simp at this; omega
      have e1 : faceIdx j 1 = 1 := by apply Fin.ext; simp [idx_val, show 1 < j.val by omega]
      simp only [coface_apply, hj, if_false, if_true, hcast0, hp, hf]
      change A.act (σ.edge (faceIdx j 0) (faceIdx j 1)) _ = A.act (σ.edge 0 1) _
      rw [e0,e1]
  · have hc := mt hcast.mp hi
    have hp : (⟨j.val-1, by omega⟩ : Fin (d+2)) ≠ 0 := by
      intro e
      have e' := congrArg Fin.val e
      have hv : i.val ≠ 0 := by intro z; exact hi (Fin.ext z)
      simp at e'
      omega
    simp [coface_apply, hi, hj, hc, hp, hf]

theorem square {G : TwoGroup} (A : GMod G.pi1) (d : Nat)
    (ω : BGSimplex G d → A.ab.carrier) (σ : BGSimplex G (d+2)) :
    coboundary A (coboundary A ω) σ = A.ab.zero := by
  rw [delta_eq, delta_eq]
  simp only [Finset.sum_apply, zero_def, map_sum, map_zsmul, Finset.smul_sum, Pi.smul_apply, smul_smul, ← Finset.sum_product']
  let P := Fin (d+3) × Fin (d+2)
  let S : Finset P := {p | p.1.val ≤ p.2.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ p : P, p ∈ S → P := fun p hp => (p.2.succ, p.1.castLT (lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.2.isLt))
  apply Finset.sum_bij φ
  · intro p hp
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ, Fin.val_castLT] at hp ⊢
    omega
  · rintro ⟨j,i⟩ h ⟨j',i'⟩ h' e
    rw [Prod.mk_inj]
    exact ⟨Fin.ext (congrArg (fun p : P => p.2.val) e), Fin.ext (by have := congrArg (fun p : P => p.1.val) e; simpa [φ] using this)⟩
  · rintro ⟨j,i⟩ hj
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hj
    refine ⟨(i.castSucc, j.pred (by intro e; subst j; simp at hj)), ?_, ?_⟩
    · simp [S]; omega
    · simp [φ]
  · rintro ⟨j,i⟩ hj
    have hji : j.val < i.succ.val := by
      have := (Finset.mem_filter.mp hj).2
      simp
      omega
    have hc := cof_comp A (j.castLT (by omega)) i.succ (by simpa using hji) ω σ
    simp only [φ, Fin.val_succ, Fin.val_castLT]
    have he : (⟨i.succ.val-1, by omega⟩ : Fin (d+2)) = i := by apply Fin.ext; simp
    have he' : (j.castLT (by omega) : Fin (d+2)).castSucc = j := by apply Fin.ext; rfl
    rw [he, he'] at hc
    rw [hc, pow_succ, mul_neg_one, neg_mul, neg_smul, neg_neg, mul_comm]

theorem edges_face {G : TwoGroup} {d : Nat} (σ : BGSimplex G (d+1)) (m : Fin (d+2)) :
    simplexEdges (faceMap m σ) = barFace m (simplexEdges σ) := by
  funext i
  by_cases h : i.val+1 < m.val
  · have e : faceIdx m i.castSucc = i.castSucc.castSucc := by simp [faceIdx, show i.val < m.val by omega]
    have e' : faceIdx m i.succ = i.succ.castSucc := by simp [faceIdx,h]
    simp [simplexEdges, barFace, faceMap, h, e, e', Fin.castSucc_succ]
  · by_cases h' : i.val+1 = m.val
    · have e : faceIdx m i.castSucc = i.castSucc.castSucc := by simp [faceIdx, show i.val < m.val by omega]
      have e' : faceIdx m i.succ = i.succ.succ := by simp [faceIdx,h]
      simp only [simplexEdges, barFace, faceMap, h, h', if_false, if_true, e, e']
      rw [← σ.edge_cocycle i.castSucc.castSucc i.castSucc.succ i.succ.succ (by simp) (by simp)]
      simp [h', Fin.castSucc_succ]
    · have e : faceIdx m i.castSucc = i.castSucc.succ := by simp [faceIdx, show ¬ i.val < m.val by omega]
      have e' : faceIdx m i.succ = i.succ.succ := by simp [faceIdx,h]
      simp [simplexEdges, barFace, faceMap,h,h',e,e', Fin.castSucc_succ]

theorem bar_eq {G : TwoGroup} (A : GMod G.pi1) (d : Nat)
    (ω : (Fin d → G.pi1.carrier) → A.ab.carrier) (σ : BGSimplex G (d+1)) :
    coboundary A (fun τ => ω (simplexEdges τ)) σ = barCoboundary A ω (simplexEdges σ) := by
  simp only [coboundary, barCoboundary, edges_face, simplexEdges]
  rfl

def make3 (G : TwoGroup) (x y z : G.pi1.carrier) (a b c : G.pi2.ab.carrier) : BGSimplex G 3 where
  edge i j := if i.val = j.val then G.pi1.one else
     if i.val = 0 then if j.val = 1 then x else if j.val = 2 then G.pi1.mul x y else G.pi1.mul x (G.pi1.mul y z)
     else if i.val = 1 then if j.val = 2 then y else G.pi1.mul y z else z
  edge_diag i := by simp
  edge_cocycle i j k hij hjk := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [G.pi1.one_mul, G.pi1.mul_one, G.pi1.mul_assoc] <;> omega
  tri i j k := if i.val = 1 then c else if j.val = 2 then b else if k.val = 2 then a else
     G.pi2.ab.add (G.pi2.ab.sub (G.pi2.ab.add a b) (G.pi2.act x c)) (G.beta x y z)
  tri_coherence i j k l hij hjk hkl := by
    have ei : i = 0 := Fin.ext (by change i.val = 0; omega)
    have ej : j = 1 := Fin.ext (by change j.val = 1; omega)
    have ek : k = 2 := Fin.ext (by change k.val = 2; omega)
    have el : l = 3 := Fin.ext (by change l.val = 3; omega)
    subst i j k l
    simp
    abel

theorem eval_eq {G : TwoGroup} (A : GMod G.pi1)
    (f : G.pi1.carrier → G.pi1.carrier → G.pi2.ab.carrier → A.ab.carrier) (σ : BGSimplex G 3) :
    coboundary A (evalCochain2 f) σ =
    A.act (σ.edge 0 1) (f (σ.edge 1 2) (σ.edge 2 3) (σ.tri 1 2 3)) -
      f (G.pi1.mul (σ.edge 0 1) (σ.edge 1 2)) (σ.edge 2 3) (σ.tri 0 2 3) +
      (f (σ.edge 0 1) (G.pi1.mul (σ.edge 1 2) (σ.edge 2 3))
        (σ.tri 0 1 3) - f (σ.edge 0 1) (σ.edge 1 2) (σ.tri 0 1 2)) := by
  have h1 := σ.edge_cocycle 0 1 2 (by decide) (by decide)
  have h2 := σ.edge_cocycle 1 2 3 (by decide) (by decide)
  rw [h1,h2]
  simp only [coboundary, AbGrp.finSum, AbGrp.altSign, evalCochain2, faceMap, faceIdx]
  norm_num
  abel

theorem tri_eq {G : TwoGroup} (σ : BGSimplex G 3) :
    σ.tri 0 1 3 = σ.tri 0 1 2 + σ.tri 0 2 3 - G.pi2.act (σ.edge 0 1) (σ.tri 1 2 3) +
      G.beta (σ.edge 0 1) (σ.edge 1 2) (σ.edge 2 3) := by
  have h := σ.tri_coherence 0 1 2 3 (by decide) (by decide) (by decide)
  simp only [add_def, sub_def] at h
  rw [← h]
  abel

theorem explicit {G : TwoGroup} (A : GMod G.pi1)
    (f : G.pi1.carrier → G.pi1.carrier → G.pi2.ab.carrier → A.ab.carrier) :
    IsTwoGroupCocycle A (evalCochain2 f) ↔
      ∀ x y z a b c,
        A.act x (f y z c) - f (G.pi1.mul x y) z b +
         (f x (G.pi1.mul y z) (a+b-G.pi2.act x c+G.beta x y z) - f x y a) = 0 := by
  simp only [IsTwoGroupCocycle, eval_eq, tri_eq, zero_def]
  constructor
  · intro h x y z a b c
    simpa [make3] using h (make3 G x y z a b c)
  · intro h σ
    exact h _ _ _ _ _ _

theorem transg {G : TwoGroup} (A : GMod G.pi1)
    (lam : G.pi1.carrier → G.pi1.carrier → A.ab.carrier) (φ : GModHom G.pi2 A) :
    IsTwoGroupCocycle A (evalCochain2 (fun x y a => A.ab.add (lam x y) (φ.toFun a))) ↔
    ∀ x y z, A.ab.add (groupCoboundary2 A lam x y z) (φ.toFun (G.beta x y z)) = A.ab.zero := by
  let F : G.pi2.ab.carrier →+ A.ab.carrier := homOf φ.toFun φ.map_add
  rw [explicit]
  simp only [add_def, zero_def, groupCoboundary2, sub_def]
  have he (x y z : G.pi1.carrier) (a b c : G.pi2.ab.carrier) :
      A.act x (lam y z + φ.toFun c) - (lam (G.pi1.mul x y) z + φ.toFun b) +
      (lam x (G.pi1.mul y z) + φ.toFun (a+b-G.pi2.act x c+G.beta x y z) -
       (lam x y + φ.toFun a)) =
       A.act x (lam y z) - lam (G.pi1.mul x y) z + (lam x (G.pi1.mul y z) - lam x y) +
        φ.toFun (G.beta x y z) := by
    rw [show A.act x (lam y z + φ.toFun c) = A.act x (lam y z) + A.act x (φ.toFun c) from A.act_add _ _ _]
    change _ = _
    change _ + _ - _ + (_ + F (a+b-G.pi2.act x c+G.beta x y z) - _) = _
    simp only [map_add, map_sub]
    change _ + _ - _ + (_ + (φ.toFun a + φ.toFun b - φ.toFun (G.pi2.act x c) + φ.toFun (G.beta x y z)) - _) = _
    rw [φ.map_act]
    abel
  simp only [he]
  constructor
  · intro h x y z
    exact h x y z 0 0 0
  · intro h x y z _ _ _
    exact h x y z

theorem nonbd : ¬ ∃ c : Bool → Bool → Bool, ∀ x y z,
    betaZ2 x y z = groupCoboundary2 modZ2Triv c x y z := by
  rintro ⟨c,h⟩
  have h1 := h true true true
  have h2 := h true false true
  change true = xor (xor (c true true) (c false true)) (xor (c true false) (c true true)) at h1
  change false = xor (xor (c false true) (c true true)) (xor (c true true) (c true false)) at h2
  cases e1 : c false true <;> cases e2 : c true false <;>
    cases e3 : c true true <;> rw [e1,e2,e3] at h1 h2 <;>
      first | (cases h1; done) | (cases h2; done)

end OMA.P_mo_233180

open OMA.P_mo_233180

theorem OMA.solution : type_of% @OMA.S_mo_233180.main := by
  refine ⟨fun G n i j h σ => face_comp i j h σ, fun G => square (G := G), fun G => bar_eq (G := G), ?_, fun G => transg (G := G), ?_, ?_⟩
  · intro G A f
    simpa only [add_def, sub_def, zero_def] using explicit A f
  · have hb : IsGroup3Cocycle modZ2Triv betaZ2 := by
      intro a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    refine ⟨hb, nonbd, ?_⟩
    rintro ⟨lam,h⟩
    let φ : GModHom modZ2Triv modZ2Triv := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
    have he := (transg (G := ⟨grpZ2, modZ2Triv, betaZ2, hb⟩) modZ2Triv lam φ).mp h
    apply nonbd
    refine ⟨lam, ?_⟩
    intro x y z
    have hh := he x y z
    change xor (groupCoboundary2 modZ2Triv lam x y z) (betaZ2 x y z) = false at hh
    cases e : groupCoboundary2 modZ2Triv lam x y z <;> cases e' : betaZ2 x y z <;>
      rw [e,e'] at hh <;> first | rfl | contradiction
  · refine ⟨?_, ?_⟩
    · intro a b c d
      rfl
    · rw [explicit]
      intro x y z a b c
      change c - b + (a+b-c+0-a) = 0
      abel

