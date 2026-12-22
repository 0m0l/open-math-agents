import OMAStatements.S_mo_499063
import Mathlib

-- Problem: mo-499063
-- Upstream: https://mathoverflow.net/questions/499063
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_499063
open OMA.S_mo_499063
noncomputable section

def I (a : A) : A := fun i j => a i (j-1)

lemma onto (l m v : A) : ∃ c d e f, curl c d = l ∧ curl d e = m ∧ curl e f = v := by
  let e := I v
  let d := I (m + X e)
  refine ⟨I (l + X d), d, e, 0, ?_, ?_, ?_⟩ <;> funext i j <;>
    simp [curl, X, Y, I, d, e]

lemma grad (s : ℕ) (a b : A) (h : EqJ s (curl a b) 0) :
    ∃ u, EqJ (s+1) (X u) a ∧ EqJ (s+1) (Y u) b := by
  refine ⟨fun i j => if i = 0 then b 0 (j-1) else a (i-1) j, ?_, ?_⟩
  · intro i j _
    simp [X]
  · rintro (_|i) j hij
    · simp [Y]
    · simpa [Y, curl, X, sub_eq_zero] using h i j (by omega)

lemma closedG {s : ℕ} {u a b : A} (h : EqJ (s+1) (X u) a)
    (k : EqJ (s+1) (Y u) b) : EqJ s (curl a b) 0 := by
  intro i j hij
  change a i (j+1) - b (i+1) j = 0
  rw [← h i (j+1) (by omega), ← k (i+1) j (by omega)]
  exact sub_self _

lemma integrate {s : ℕ} {a g b : A} (h : EqJ s (curl a g) 0)
    (k : EqJ s (curl g b) 0) :
    ∃ u, Pair (s+1) u a b ∧ EqJ (s+1) (Y (X u)) g := by
  obtain ⟨x,xa,xg⟩ := grad s a g h
  obtain ⟨y,yg,yb⟩ := grad s g b k
  have hc : EqJ (s+1) (curl x y) 0 := by
    intro i j hij
    exact sub_eq_zero.mpr ((xg i j hij).trans (yg i j hij).symm)
  obtain ⟨u,hx,hy⟩ := grad _ _ _ hc
  refine ⟨u, ⟨?_,?_⟩,?_⟩ <;> intro i j hij
  · exact (hx (i+1) j (by omega)).trans (xa i j hij)
  · exact (hy i (j+1) (by omega)).trans (yb i j hij)
  · exact (hx i (j+1) (by omega)).trans (xg i j hij)

lemma D (s : ℕ) (a b : A) : (∃ u, Pair (s+2) u a b) ↔ EqJ s (cross a b) 0 := by
  constructor
  · rintro ⟨u,h,k⟩ i j hij
    exact sub_eq_zero.mpr ((h i (j+2) (by omega)).symm.trans (k (i+2) j (by omega)))
  · intro h
    obtain ⟨g,hg,kg⟩ := grad s (Y a) (X b) h
    obtain ⟨u,hu,_⟩ := integrate (s := s+1) (a := a) (g := g) (b := b)
      (fun i j hij => sub_eq_zero.mpr (hg i j hij).symm)
      (fun i j hij => sub_eq_zero.mpr (kg i j hij))
    exact ⟨u,hu⟩

lemma H (s : ℕ) (c d e f : A) : (∃ u, Full (s+1) u c d e f) ↔
    EqJ s (curl c d) 0 ∧ EqJ s (curl d e) 0 ∧ EqJ s (curl e f) 0 := by
  constructor
  · rintro ⟨u,h,k,l,m⟩
    exact ⟨closedG h k, closedG (u := Y (X u)) k l, closedG l m⟩
  · rintro ⟨h,k,l⟩
    obtain ⟨a,ac,ad⟩ := grad _ _ _ h
    obtain ⟨g,gd,ge⟩ := grad _ _ _ k
    obtain ⟨b,be,bf⟩ := grad _ _ _ l
    obtain ⟨u,⟨ua,ub⟩,_⟩ := integrate (s := s+1) (a := a) (g := g) (b := b)
      (fun i j hij => sub_eq_zero.mpr ((ad i j hij).trans (gd i j hij).symm))
      (fun i j hij => sub_eq_zero.mpr ((ge i j hij).trans (be i j hij).symm))
    exact ⟨u, fun i j hij => (ua (i+1) j (by omega)).trans (ac i j hij),
      fun i j hij => (ua i (j+1) (by omega)).trans (ad i j hij),
      fun i j hij => (ub (i+1) j (by omega)).trans (be i j hij),
      fun i j hij => (ub i (j+1) (by omega)).trans (bf i j hij)⟩

lemma extendG {s : ℕ} {a c d : A} (h : EqJ s (c - X a) 0)
    (k : EqJ s (d - Y a) 0) (l : EqJ s (curl c d) 0) :
    ∃ b, EqJ (s+1) b a ∧ EqJ (s+1) (X b) c ∧ EqJ (s+1) (Y b) d := by
  obtain ⟨b,hb,kb⟩ := grad _ _ _ l
  refine ⟨fun i j => if i+j = 0 then a i j else b i j, ?_, ?_, ?_⟩
  · rintro (_|i) (_|j) hij
    · rfl
    · exact (kb 0 j (by omega)).trans (sub_eq_zero.mp (k 0 j (by omega)))
    · exact (hb i 0 (by omega)).trans (sub_eq_zero.mp (h i 0 (by omega)))
    · exact (hb i (j+1) (by omega)).trans (sub_eq_zero.mp (h i (j+1) (by omega)))
  · intro i j hij
    simpa [X] using hb i j hij
  · intro i j hij
    simpa [Y] using kb i j hij

lemma P1 (s : ℕ) (a b c d e f : A) : (∃ u, Six (s+1) u a b c d e f) ↔
    Seven s a b c d e f 0 0 0 0 0 0 0 := by
  constructor
  · rintro ⟨u,⟨ua,ub⟩,hf⟩
    obtain ⟨hc,hd,he,hf'⟩ := hf
    exact ⟨fun i j hij => sub_eq_zero.mpr ((hc i j (by omega)).symm.trans (ua (i+1) j (by omega))),
      fun i j hij => sub_eq_zero.mpr ((hd i j (by omega)).symm.trans (ua i (j+1) (by omega))),
      fun i j hij => sub_eq_zero.mpr ((he i j (by omega)).symm.trans (ub (i+1) j (by omega))),
      fun i j hij => sub_eq_zero.mpr ((hf' i j (by omega)).symm.trans (ub i (j+1) (by omega))),
      (H s c d e f).mp ⟨u,hc,hd,he,hf'⟩⟩
  · rintro ⟨h,k,l,m,x,y,z⟩
    obtain ⟨A',ha,ac,ad⟩ := extendG h k x
    obtain ⟨B',hb,be,bf⟩ := extendG l m z
    have hc : EqJ s (cross A' B') 0 := by
      intro i j hij
      exact sub_eq_zero.mpr ((ad i (j+1) (by omega)).trans
        ((sub_eq_zero.mp (y i j hij)).trans (be (i+1) j (by omega)).symm))
    obtain ⟨u,ua,ub⟩ := (D s _ _).mpr hc
    exact ⟨u, ⟨fun i j hij => (ua i j (by omega)).trans (ha i j hij),
      fun i j hij => (ub i j (by omega)).trans (hb i j hij)⟩,
      fun i j hij => (ua (i+1) j (by omega)).trans (ac i j hij),
      fun i j hij => (ua i (j+1) (by omega)).trans (ad i j hij),
      fun i j hij => (ub (i+1) j (by omega)).trans (be i j hij),
      fun i j hij => (ub i (j+1) (by omega)).trans (bf i j hij)⟩

lemma compat {s : ℕ} {a c d p q l : A} (h : EqJ (s+1) (c - X a) p)
    (k : EqJ (s+1) (d - Y a) q) (g : EqJ (s+1) (curl c d) l) :
    EqJ s (curl p q - l) 0 := by
  intro i j hij
  change p i (j+1) - q (i+1) j - l i j = 0
  rw [← h i (j+1) (by omega), ← k (i+1) j (by omega), ← g i j (by omega)]
  simp only [curl, X, Y, Pi.sub_apply]
  ring

lemma liftG {s : ℕ} {c d p q l : A} (h : curl c d = l)
    (k : EqJ s (curl p q - l) 0) :
    ∃ a, EqJ (s+1) (c - X a) p ∧ EqJ (s+1) (d - Y a) q := by
  subst l
  have hc : EqJ s (curl (c-p) (d-q)) 0 := by
    intro i j hij
    have hh := k i j hij
    simp only [curl, X, Y, Pi.sub_apply, Pi.zero_apply] at *
    linarith
  obtain ⟨a,ha,ka⟩ := grad _ _ _ hc
  refine ⟨a, ?_, ?_⟩ <;> intro i j hij
  · simp only [Pi.sub_apply, ha i j hij, sub_sub_cancel]
  · simp only [Pi.sub_apply, ka i j hij, sub_sub_cancel]

lemma symD (s : ℕ) (u : A) : Pair s u 0 0 ↔ Box (s+2) u := by
  constructor
  · rintro ⟨h,k⟩ i j hij (hi|hj)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [add_comm]
      exact h i j (by omega)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm]
      exact k i j (by omega)
  · intro h
    exact ⟨fun i j hij => h (i+2) j (by omega) (by omega),
      fun i j hij => h i (j+2) (by omega) (by omega)⟩

lemma symH (s : ℕ) (u : A) : Full s u 0 0 0 0 ↔ Quadratic (s+3) u := by
  constructor
  · rintro ⟨a,b,c,d⟩ (_|(_|(_|i))) j hij hj
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
      rw [add_comm]
      exact d 0 j (by omega)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
      rw [add_comm 2 j]
      exact c 0 j (by omega)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [add_comm 1 j]
      exact b 0 j (by omega)
    · exact a i j (by omega)
  · intro h
    exact ⟨fun i j hij => h (i+3) j (by omega) (by omega),
      fun i j hij => h (i+2) (j+1) (by omega) (by omega),
      fun i j hij => h (i+1) (j+2) (by omega) (by omega),
      fun i j hij => h i (j+3) (by omega) (by omega)⟩

lemma symP (s : ℕ) (u : A) : Six s u 0 0 0 0 0 0 ↔ Box (s+3) u := by
  unfold Six
  rw [symD, symH]
  constructor
  · rintro ⟨h,k⟩ i j hij he
    by_cases ht : i+j ≤ s+2
    · exact h i j ht he
    · exact k i j hij (by omega)
  · intro h
    exact ⟨fun i j hij => h i j (by omega), fun i j hij _ => h i j hij (by omega)⟩

lemma cutEq (n : ℕ) (a b : A) : cutJ n a = cutJ n b ↔ EqJ n a b := by
  constructor
  · intro h i j hij
    simpa [cutJ] using congrFun h (⟨⟨i+j,by omega⟩,⟨i,by change i < i+j+1; omega⟩⟩ : Ix n)
  · intro h
    funext p
    exact h _ _ (by have := p.2.isLt; omega)

lemma pro (s : ℕ) (u : Jet (s+3)) (a b c d e f : A) :
    prolong s u = ![cutJ s a,cutJ s b,cutJ s c,cutJ s d,cutJ s e,cutJ s f] ↔
      Six s (readJ u) a b c d e f := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    · exact (cutEq _ _ _).mp (congrFun h 0)
    · exact (cutEq _ _ _).mp (congrFun h 1)
    · exact (cutEq _ _ _).mp (congrFun h 2)
    · exact (cutEq _ _ _).mp (congrFun h 3)
    · exact (cutEq _ _ _).mp (congrFun h 4)
    · exact (cutEq _ _ _).mp (congrFun h 5)
  · rintro ⟨⟨ha,hb⟩,hc,hd,he,hf⟩
    funext k
    fin_cases k
    · exact (cutEq _ _ _).mpr ha
    · exact (cutEq _ _ _).mpr hb
    · exact (cutEq _ _ _).mpr hc
    · exact (cutEq _ _ _).mpr hd
    · exact (cutEq _ _ _).mpr he
    · exact (cutEq _ _ _).mpr hf

lemma sameFin {n m : ℕ} (a : Fin n) (b : Fin m) (h : n = m) (k : a.val = b.val) : HEq a b := by
  subst m
  exact heq_of_eq (Fin.ext k)

lemma bound (s : ℕ) : Module.finrank ℝ (LinearMap.ker (prolong s)) ≤ 4 := by
  let L : LinearMap.ker (prolong s) →ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) :=
    { toFun := fun u p => readJ u.val p.1.val p.2.val
      map_add' := by
        intro u v
        funext p
        simp only [readJ, Submodule.coe_add, Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro c u
        funext p
        simp only [readJ, Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply]
        split <;> simp }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hz : prolong s u.val = ![cutJ s 0,cutJ s 0,cutJ s 0,cutJ s 0,cutJ s 0,cutJ s 0] := by
      rw [LinearMap.mem_ker.mp u.property]
      funext k
      fin_cases k <;> rfl
    have hb := (symP s _).mp ((pro s _ _ _ _ _ _ _).mp hz)
    have h : EqJ (s+3) (readJ u.val) 0 := by
      intro i j hij
      by_cases he : 2 ≤ i ∨ 2 ≤ j
      · exact hb i j hij he
      · exact congrFun hu (⟨i,by omega⟩,⟨j,by omega⟩)
    apply Subtype.ext
    funext p
    have hp : p.2.val + (p.1.val - p.2.val) = p.1.val := by omega
    have hh := h p.2.val (p.1.val-p.2.val) (by omega)
    rw [readJ, dif_pos (by omega)] at hh
    convert hh using 2
    exact Sigma.ext (Fin.ext hp.symm) (sameFin _ _ (by simp [hp]) rfl)
    rfl
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

lemma dim (n : ℕ) : Module.finrank ℝ (Jet n) * 2 = (n+1)*(n+2) := by
  rw [Module.finrank_pi, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (n+1), add_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  ring

lemma dims (e n : ℕ) : Module.finrank ℝ (Fin e → Jet n) = e * Module.finrank ℝ (Jet n) := by
  rw [Module.finrank_pi_fintype]
  simp

lemma noShort (q e : ℕ) (h : Short q e) : False := by
  have eq (s : ℕ) : ∃ k : ℕ, k ≤ 4 ∧
      e*((s+1)*(s+2)) + (s+q+4)*(s+q+5) = 6*((s+q+1)*(s+q+2)) + k*2 := by
    obtain ⟨L,hL,hs⟩ := h s
    refine ⟨_,bound (s+q),?_⟩
    have h1 := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, ← hL, dims, dims] at h1
    have h2 := (prolong (s+q)).finrank_range_add_finrank_ker
    rw [← dim s, ← dim (s+q), show (s+q+4)*(s+q+5) = _ from (dim (s+q+3)).symm]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
    exact congrArg (· * 2) (by omega)
  obtain ⟨a,ha,h0⟩ := eq 0
  obtain ⟨b,hb,h1⟩ := eq 10
  obtain ⟨c,hc,h2⟩ := eq 20
  ring_nf at h0 h1 h2
  omega

lemma symbolsAll : Symbols := by
  refine ⟨symD,symP,symH,?_,?_,?_,?_⟩
  · refine ⟨fun i j => if i = 1 ∧ j = 1 then 1 else 0, (symD _ _).mpr ?_, by simp⟩
    intro i j _ h
    exact if_neg (by omega)
  · intro s u h
    have hu := (symD _ _).mp h
    refine ⟨fun i j => if i+j ≤ s+2 then u i j else 0,
      fun i j hij => if_pos hij, fun t => (symD _ _).mpr ?_⟩
    intro i j _ he
    dsimp only
    split
    · exact hu i j (by assumption) he
    · rfl
  · intro s u h
    have hu := (symP _ _).mp h
    refine ⟨fun i j => if i+j ≤ s+3 then u i j else 0,
      fun i j hij => if_pos hij, fun t => (symP _ _).mpr ?_⟩
    intro i j _ he
    dsimp only
    split
    · exact hu i j (by assumption) he
    · rfl
  · intro s u h
    have hu := (symH _ _).mp h
    refine ⟨fun i j => if i+j ≤ s+3 then u i j else 0,
      fun i j hij => if_pos hij, fun t => (symH _ _).mpr ?_⟩
    intro i j _ he
    dsimp only
    split
    · exact hu i j (by assumption) he
    · rfl

lemma complexes : ComplexD ∧ ComplexH ∧ ComplexP := by
  refine ⟨⟨D,?_,?_⟩,⟨H,onto,?_⟩,P1,?_,?_⟩
  · intro w
    refine ⟨I (I w),0,?_⟩
    funext i j
    simp [cross, X, Y, I]
  · refine ⟨fun _ _ => 1,0,fun h => ?_⟩
    have hh := (D 0 _ _).mp h 0 0 (by decide)
    norm_num [cross,X,Y] at hh
  · refine ⟨fun _ _ => 1,0,0,0,fun h => ?_⟩
    have hh := ((H 0 _ _ _ _).mp h).1 0 0 (by decide)
    norm_num [curl,X,Y] at hh
  · intro s p q r t l m v
    constructor
    · rintro ⟨a,b,c,d,e,f,h,k,x,y,g,_,z⟩
      exact ⟨compat h k g,compat x y z⟩
    · rintro ⟨h,k⟩
      obtain ⟨c,d,e,f,x,y,z⟩ := onto l m v
      obtain ⟨a,ha,ka⟩ := liftG x h
      obtain ⟨b,hb,kb⟩ := liftG z k
      exact ⟨a,b,c,d,e,f,ha,ka,hb,kb,fun i j _ => congrFun (congrFun x i) j,
        fun i j _ => congrFun (congrFun y i) j,fun i j _ => congrFun (congrFun z i) j⟩
  · intro w z
    exact ⟨0,0,0,0,curl 0 0 - w,curl 0 0 - z,sub_sub_cancel _ _,sub_sub_cancel _ _⟩

end
end OMA.Aux_mo_499063

open OMA.Aux_mo_499063 in
theorem OMA.solution : type_of% @OMA.S_mo_499063.main := by
  exact ⟨symbolsAll,complexes.1,complexes.2.1,complexes.2.2,pro,noShort⟩
