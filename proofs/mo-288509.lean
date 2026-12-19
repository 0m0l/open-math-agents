import OMAStatements.S_mo_288509
import Mathlib

-- Problem: mo-288509
-- Upstream: https://mathoverflow.net/questions/288509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_288509
open OMA.S_mo_288509
variable {G : Grp} {S T : List G.carrier} {m n : ℕ} {a b : G.carrier}

lemma mono (h : Ball G S m a) (l : m ≤ n) : Ball G S n a := by
  induction h generalizing n with
  | one => exact .one _
  | step_pos hs _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .step_pos hs (ih (by omega))
  | step_neg hs _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .step_neg hs (ih (by omega))

lemma prodBall (h : Ball G S m a) (k : Ball G S n b) :
    Ball G S (m+n) (G.mul a b) := by
  induction h with
  | one => rw [G.one_mul]; exact mono k (by omega)
  | step_pos hs _ ih => rw [Nat.succ_add, G.mul_assoc]; exact .step_pos hs ih
  | step_neg hs _ ih => rw [Nat.succ_add, G.mul_assoc]; exact .step_neg hs ih

abbrev groupOf (D : Grp) : Group D.carrier :=
  letI : Mul D.carrier := ⟨D.mul⟩
  letI : Inv D.carrier := ⟨D.inv⟩
  letI : One D.carrier := ⟨D.one⟩
  Group.ofLeftAxioms D.mul_assoc D.one_mul D.inv_mul

lemma inverse (h : Ball G S m a) : Ball G S m (G.inv a) := by
  let := groupOf G
  change Ball G S m a⁻¹
  induction h with
  | one => change Ball G S _ (1 : G.carrier)⁻¹; rw [inv_one]; exact .one _
  | @step_pos k s g hs _ ih =>
    change Ball G S _ (s * g)⁻¹
    rw [mul_inv_rev]
    apply prodBall ih
    rw [← mul_one s⁻¹]
    exact .step_neg hs (.one 0)
  | @step_neg k s g hs _ ih =>
    change Ball G S _ (s⁻¹ * g)⁻¹
    rw [mul_inv_rev, inv_inv]
    apply prodBall ih
    rw [← mul_one s]
    exact .step_pos hs (.one 0)

lemma bound (h : ∀ s ∈ S, ∃ k, Ball G T k s) :
    ∃ k, ∀ s ∈ S, Ball G T k s := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons s l ih =>
    obtain ⟨i, hi⟩ := h s (by simp)
    obtain ⟨j, hj⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨i+j, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mono hi (by omega)
    · exact mono (hj x hx) (by omega)

lemma scale {c k : ℕ} (h : ∀ s ∈ S, Ball G T k s) (l : k ≤ c)
    (p : Ball G S n a) : Ball G T (c*n) a := by
  induction p with
  | one => exact .one _
  | step_pos hs _ ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact prodBall (mono (h _ hs) l) ih
  | step_neg hs _ ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact prodBall (inverse (mono (h _ hs) l)) ih

lemma mapped {Q : Grp} (f : GrpHom G Q) (p : Ball G S n a) :
    Ball Q (S.map f.toFun) n (f.toFun a) := by
  let := groupOf G
  let := groupOf Q
  let F : G.carrier →* Q.carrier := MonoidHom.mk' f.toFun f.map_mul
  change Ball Q _ _ (F a)
  induction p with
  | one => change Ball Q _ _ (F 1); rw [map_one]; exact .one _
  | @step_pos k s g hs _ ih =>
    change Ball Q _ _ (F (s*g))
    rw [map_mul]
    exact .step_pos (List.mem_map_of_mem hs) ih
  | @step_neg k s g hs _ ih =>
    change Ball Q _ _ (F (s⁻¹*g))
    rw [map_mul, map_inv]
    exact .step_neg (List.mem_map_of_mem hs) ih

lemma subsetBall {c : ℕ} {x : ℕ → G.carrier} (h : ∀ k, Ball G S (c*(k+1)) (x k))
    (f : Fin m → Bool) : Ball G S (c*(m*m)) (subsetProd G x m f) := by
  induction m with
  | zero => exact .one _
  | succ k ih =>
    rw [subsetProd]
    split
    · exact mono (prodBall (h k) (ih _)) (by rw [← Nat.mul_add]; gcongr; nlinarith)
    · exact mono (ih _) (by gcongr <;> omega)

abbrev pack (D : Type) [Group D] : Grp :=
  ⟨D, 1, (· * ·), Inv.inv, mul_assoc, one_mul, inv_mul_cancel⟩

open Matrix
abbrev M := SpecialLinearGroup (Fin 2) ℤ

def entries (x : M) : SL2ZMat :=
  ⟨x.val 0 0, x.val 0 1, x.val 1 0, x.val 1 1, by
    rw [← det_fin_two]; exact x.property⟩

lemma injEntries : Function.Injective entries := by
  intro x y h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg SL2ZMat.a h
  · exact congrArg SL2ZMat.b h
  · exact congrArg SL2ZMat.c h
  · exact congrArg SL2ZMat.d h

lemma surjEntries : Function.Surjective entries := by
  intro x
  exact ⟨⟨!![x.a, x.b; x.c, x.d], by simp [det_fin_two, x.det_one]⟩, rfl⟩

lemma separate (g : M) (hg : g ≠ 1) :
    ∃ (F : Grp) (phi : GrpHom (pack M) F) (L : List F.carrier),
      (∀ y : F.carrier, y ∈ L) ∧ phi.toFun g ≠ F.one := by
  classical
  have hn : ¬ ∀ i j, g.val i j = (1 : M).val i j :=
    fun h => hg (Matrix.SpecialLinearGroup.ext _ _ h)
  push Not at hn
  obtain ⟨i,j,h⟩ := hn
  let d := g.val i j - (1 : M).val i j
  let q := d.natAbs + 1
  have : NeZero q := ⟨by unfold q; omega⟩
  let D := SpecialLinearGroup (Fin 2) (ZMod q)
  let f : M →* D := SpecialLinearGroup.map (Int.castRingHom (ZMod q))
  let := Fintype.ofFinite D
  refine ⟨pack D, ⟨f, f.map_mul⟩, (Finset.univ : Finset D).toList, ?_, ?_⟩
  · intro y
    exact Finset.mem_toList.mpr (Finset.mem_univ _)
  · change f g ≠ 1
    intro he
    have hh := congrArg (fun z : D => z.val i j) (he.trans (map_one f).symm)
    have hz : (d : ZMod q) = 0 := by
      unfold d
      rw [Int.cast_sub, sub_eq_zero]
      exact hh
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp hz)
    have hp : d.natAbs > 0 := Int.natAbs_pos.mpr (sub_ne_zero.mpr h)
    have := Nat.le_of_dvd hp hd
    rw [Int.natAbs_natCast] at this
    exact Nat.not_succ_le_self _ this

def A : M := ⟨!![1, 2; 0, 1], by norm_num [det_fin_two]⟩
def B : M := ⟨!![1, 0; 2, 1], by norm_num [det_fin_two]⟩
def u (x : M) := x.val 0 0 + x.val 0 1
def v (x : M) := x.val 1 0 + x.val 1 1
def good (x : M) := 0 < u x ∧ 0 < v x

lemma valProduct (x y : M) : (x*y).val = x.val * y.val := rfl

lemma left {x : M} (h : good x) : good (A*x) ∧ v (A*x) < u (A*x) := by
  unfold good u v at *
  rw [valProduct]
  simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  omega

lemma right {x : M} (h : good x) : good (B*x) ∧ u (B*x) < v (B*x) := by
  unfold good u v at *
  rw [valProduct]
  simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  omega

lemma grow (k : ℕ) : ∃ L : List M, L.Nodup ∧ L.length = 2^k ∧
    ∀ x ∈ L, good x ∧ Ball (pack M) [A,B] k x := by
  induction k with
  | zero =>
    refine ⟨[1], by simp, by simp, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨by simp [good,u,v,one_apply], .one _⟩
  | succ k ih =>
    obtain ⟨L,hl,he,h⟩ := ih
    refine ⟨L.map (A * ·) ++ L.map (B * ·), ?_, by simp [he,pow_succ]; omega, ?_⟩
    · apply List.Nodup.append (hl.map (mul_right_injective A)) (hl.map (mul_right_injective B))
      intro z ha hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hb
      have t := (right (h y hy).1).2
      rw [eq] at t
      exact (lt_asymm t (left (h x hx).1).2)
    · intro z hz
      rcases List.mem_append.mp hz with ha | hb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact ⟨(left (h x hx).1).1, .step_pos (G := pack M) (s := A) (by simp) (h x hx).2⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
        exact ⟨(right (h x hx).1).1, .step_pos (G := pack M) (s := B) (by simp) (h x hx).2⟩

abbrev Z : Grp := ⟨ℤ,0,(· + ·),Neg.neg,add_assoc,zero_add,neg_add_cancel⟩
def gens : List ℤ := [1,-1]

lemma shift (n : ℕ) (s g : ℤ) (hs : s = 1 ∨ s = -1) (ih : -(n : ℤ) ≤ g ∧ g ≤ n) :
    -(↑(n+1) : ℤ) ≤ s + g ∧ s + g ≤ ↑(n+1) := by omega

lemma inside {k : ℕ} {x : Z.carrier} (h : Ball Z gens k x) :
    -(k : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ k := by
    induction h with
    | one => change -(_ : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ _; omega
    | @step_pos n s g hs _ ih =>
      change s ∈ ([1,-1] : List ℤ) at hs
      simp at hs
      exact shift n s g hs ih
    | @step_neg n s g hs _ ih =>
      change s ∈ ([1,-1] : List ℤ) at hs
      simp at hs
      exact shift n (-(s : ℤ)) g (by rcases hs with rfl | rfl <;> norm_num) ih
lemma interval (k : ℕ) (x : ℤ) : Ball Z gens k x ↔ -(k : ℤ) ≤ x ∧ x ≤ k := by
  constructor
  · exact inside
  · induction k generalizing x with
    | zero =>
      intro h
      have : x = 0 := by omega
      subst x
      exact .one _
    | succ k ih =>
      intro h
      by_cases hz : x = 0
      · subst x
        exact .one _
      by_cases hx : 0 < x
      · have p := Ball.step_pos (G := Z) (S := gens) (s := (1 : ℤ))
          (by simp [gens]) (ih (x-1) (by omega))
        change Ball Z gens (k+1) ((1 : ℤ) + (x-1)) at p
        rwa [show (1 : ℤ) + (x-1) = x by omega] at p
      · have p := Ball.step_neg (G := Z) (S := gens) (s := (1 : ℤ))
          (by simp [gens]) (ih (x+1) (by omega))
        change Ball Z gens (k+1) ((-1 : ℤ) + (x+1)) at p
        rwa [show (-1 : ℤ) + (x+1) = x by omega] at p

end OMA.Aux_mo_288509

open OMA.S_mo_288509 OMA.Aux_mo_288509

theorem OMA.solution : type_of% @OMA.S_mo_288509.main := by
  refine ⟨?_, fun _ _ f _ _ _ => mapped f, fun _ _ _ _ _ _ => prodBall, ?_, ?_, ?_⟩
  · intro G S T h k
    obtain ⟨i,hi⟩ := bound h
    obtain ⟨j,hj⟩ := bound k
    exact ⟨i+j+1, by omega, fun _ _ => ⟨scale hi (by omega), scale hj (by omega)⟩⟩
  · intro G S C x _ h hi m _
    classical
    let L := (Finset.univ : Finset (Fin m → Bool)).toList
    refine ⟨L.map (subsetProd G x m), (Finset.nodup_toList _).map (hi m), ?_, ?_⟩
    · simp [L]
    · intro g hg
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
      exact subsetBall h f
  · refine ⟨pack M, entries, [A,B], fun _ _ h => injEntries h, surjEntries, rfl, separate, ?_⟩
    intro n
    obtain ⟨L,hl,he,h⟩ := grow n
    exact ⟨L,hl,he,fun x hx => (h x hx).2⟩
  · refine ⟨Z, id, gens, fun _ _ h => h, fun z => ⟨z,rfl⟩, rfl, interval, ?_, ?_⟩
    · intro n
      refine ⟨(Finset.Icc (-(n : ℤ)) n).toList, Finset.nodup_toList _, ?_, ?_⟩
      · rw [Finset.length_toList, Int.card_Icc]
        omega
      · intro x
        rw [Finset.mem_toList, Finset.mem_Icc, interval]
    · intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [pow_succ]
        nlinarith
