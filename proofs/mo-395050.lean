import OMAStatements.S_mo_395050
import Mathlib

-- Problem: mo-395050
-- Upstream: https://mathoverflow.net/questions/395050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_395050 Finset
namespace OMA.Aux_mo_395050
variable {V A I K : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] [Group K]

lemma uniq {T : Module.End ℂ V} {v w u : V} (h : ExpAt T v w) (j : ExpAt T v u) :
    w = u := by
  obtain ⟨c,m,hc,rc,zc,rfl⟩ := h
  obtain ⟨d,n,hd,rd,zd,rfl⟩ := j
  have e : c = d := by
    funext k
    induction k with
    | zero => exact hc.trans hd.symm
    | succ k ih =>
      apply smul_right_injective V (show (k : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
      exact (rc k).symm.trans ((congrArg T ih).trans (rd k))
  subst d
  calc
    _ = ∑ i ∈ range (m+n), c i := sum_subset (range_mono (by omega))
      (fun i _ hi => zc i (by simp at hi; exact hi))
    _ = _ := (sum_subset (range_mono (by omega : n ≤ m+n))
      (fun i _ hi => zd i (by simp at hi; exact hi))).symm

open Finset.HasAntidiagonal in
lemma prodExp (L : A →ₗ[ℂ] Module.End ℂ V) {S : Module.End ℂ A} {T : Module.End ℂ V}
    (der : ∀ a v, T (L a v) = L (S a) v + L a (T v))
    {a b : A} {v w : V} (ha : ExpAt S a b) (hv : ExpAt T v w) :
    ExpAt T (L a v) (L b w) := by
  obtain ⟨c,m,hc,rc,zc,rfl⟩ := ha
  obtain ⟨d,n,hd,rd,zd,rfl⟩ := hv
  let f : ℕ × ℕ → V := fun p => L (c p.1) (d p.2)
  have z (p : ℕ × ℕ) (hp : m ≤ p.1 ∨ n ≤ p.2) : f p = 0 := by
    rcases hp with h|h
    · simp [f, zc _ h]
    · simp [f, zd _ h]
  refine ⟨fun k => ∑ p ∈ antidiagonal k, f p, m+n, ?_, ?_, ?_, ?_⟩
  · simp [f,hc,hd]
  · intro k
    have e : ((k : ℂ) + 1) • ∑ p ∈ antidiagonal (k+1), f p =
        (∑ p ∈ antidiagonal (k+1), (p.1 : ℂ) • f p) +
        ∑ p ∈ antidiagonal (k+1), (p.2 : ℂ) • f p := by
      rw [smul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [← add_smul, ← Nat.cast_add, (show p.1 + p.2 = k+1 from by simpa using hp), Nat.cast_succ]
    rw [e, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'
      (f := fun p => (p.2 : ℂ) • f p), map_sum]
    simp only [Nat.cast_zero, zero_smul, zero_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp [f, der, rc, rd]
  · intro k hk
    apply sum_eq_zero
    intro p hp
    apply z
    simp at hp
    omega
  · have maps : ∀ p ∈ range m ×ˢ range n, p.1+p.2 ∈ range (m+n) := by
      simp only [mem_product, mem_range]
      rintro p ⟨h,j⟩
      omega
    calc
      _ = ∑ k ∈ range (m+n), ∑ p ∈ range m ×ˢ range n with p.1+p.2 = k, f p := by
        apply sum_congr rfl
        intro k _
        symm
        apply sum_subset
        · intro p hp
          simpa using (mem_filter.mp hp).2
        · intro p hp hn
          apply z
          simp at hp
          simp [hp] at hn
          omega
      _ = _ := by
        rw [sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1+p.2) maps f, sum_product]
        simp [f, map_sum, LinearMap.sum_apply]
        exact sum_comm

open Polynomial in
lemma stable (W : Submodule ℂ V) (T : Module.End ℂ V) (v : V)
    (h : ∀ t : ℂ, ∃ w ∈ W, ExpAt (t • T) v w) : T v ∈ W := by
  obtain ⟨w,_,hw⟩ := h 1
  rw [one_smul] at hw
  obtain ⟨c,m,hc,rc,zc,_⟩ := hw
  have mem (t : ℂ) : ∑ i ∈ range m, t^i • c i ∈ W := by
    obtain ⟨u,hu,he⟩ := h t
    have e : ExpAt (t • T) v (∑ i ∈ range m, t^i • c i) := by
      refine ⟨fun i => t^i • c i, m, by simp [hc], ?_, ?_, rfl⟩
      · intro i
        simp only [LinearMap.smul_apply, map_smul, rc, pow_succ, smul_smul]
        congr 1
        ring
      · intro i hi
        simp [zc i hi]
    rwa [uniq e he]
  have h1 : c 1 ∈ W := by
    by_cases hm : 1 < m
    · apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ (c 1) = 0
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      have ep : (∑ i ∈ range m, C (l (W.mkQ (c i))) * X^i) = 0 := by
        apply Polynomial.funext
        intro t
        have et : W.mkQ (∑ i ∈ range m, t^i • c i) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).mpr (mem t)
        simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero, map_sum, map_smul, smul_eq_mul, map_zero, mul_comm] using congrArg l et
      have := congrArg (fun p : ℂ[X] => p.coeff 1) ep
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, hm] using this
    · rw [zc 1 (by omega)]
      exact W.zero_mem
  rw [← hc, rc]
  exact W.smul_mem _ h1

omit [AddCommGroup A] [Module ℂ A] in
lemma glue (O : Subalgebra ℂ (K → ℂ)) (g : I → K) (D : I → Module.End ℂ V)
    (diag : A → Module.End ℂ V)
    (gen : ∀ P : K → Prop, P 1 → (∀ i k, P k → P (g i * k)) → ∀ k, P k)
    (localAct : ∀ W : Submodule ℂ V, Piece diag W →
      ∃ r : K →* Module.End ℂ W, Regular O r ∧
        ∀ i (v : W), ExpAt (D i) v.val (r (g i) v).val)
    (pieces : ∀ v w : V, ∃ W : Submodule ℂ V, Piece diag W ∧ v ∈ W ∧ w ∈ W) :
    ∃ R : K →* Module.End ℂ V, Integrates O g D R := by
  classical
  choose r reg exp using localAct
  have orbits (v : V) : ∃ f : K → V, f 1 = v ∧
      ∀ i k, ExpAt (D i) (f k) (f (g i * k)) := by
    obtain ⟨W,h,hv,_⟩ := pieces v v
    refine ⟨fun k => (r W h k ⟨v,hv⟩).val, by simp, ?_⟩
    intro i k
    simp only [map_mul]
    exact exp W h i _
  choose F one step using orbits
  have agree (W : Submodule ℂ V) (h : Piece diag W) (v : W) :
      ∀ k, F v.val k = (r W h k v).val := by
    apply gen
    · simp [one]
    intro i k ih
    simp only [map_mul]
    have e := step v.val i k
    rw [ih] at e
    exact uniq e (exp W h i _)
  let B (k : K) : Module.End ℂ V :=
    { toFun := fun v => F v k
      map_add' := by
        intro v w
        obtain ⟨W,h,hv,hw⟩ := pieces v w
        erw [agree W h (⟨v,hv⟩ + ⟨w,hw⟩ : W) k, agree W h ⟨v,hv⟩ k,
          agree W h ⟨w,hw⟩ k, map_add]
        rfl
      map_smul' := by
        intro t v
        obtain ⟨W,h,hv,_⟩ := pieces v v
        erw [agree W h (t • (⟨v,hv⟩ : W)) k, agree W h ⟨v,hv⟩ k, map_smul]
        rfl }
  let R : K →* Module.End ℂ V :=
    { toFun := B
      map_one' := LinearMap.ext one
      map_mul' := by
        intro k j
        apply LinearMap.ext
        intro v
        change F v (k*j) = F (F v j) k
        obtain ⟨W,h,hv,_⟩ := pieces v v
        rw [agree W h ⟨v,hv⟩, agree W h ⟨v,hv⟩, agree W h, map_mul]
        rfl }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v l
    obtain ⟨W,h,hv,_⟩ := pieces v v
    have e : (fun k => l (R k v)) = fun k =>
        (l.comp W.subtype) (r W h k ⟨v,hv⟩) :=
      funext fun k => congrArg l (agree W h ⟨v,hv⟩ k)
    rw [e]
    exact reg W h _ _
  · intro i v
    have e := step v i 1
    rw [one, mul_one] at e
    exact e
  · intro v w
    obtain ⟨W,h,hv,hw⟩ := pieces v w
    refine ⟨W,h.1,hv,hw,?_⟩
    intro k u hu
    change F u k ∈ W
    rw [agree W h ⟨u,hu⟩]
    exact Subtype.property _

end OMA.Aux_mo_395050

open OMA.Aux_mo_395050

theorem OMA.solution : type_of% @OMA.S_mo_395050.main := by
  intro V A I K _ _ _ _ _ O g x br Ad L diag D ad gen span scale adj lie localAct
  constructor
  · intro pieces
    obtain ⟨R,hR⟩ := glue O g D diag gen localAct pieces
    refine ⟨R, ⟨hR, ?_⟩, ?_⟩
    · apply gen
      · simp
      intro i k ih a v
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih]
      have der (b : A × A) (u : V) :
          D i (L b u) = L (ad i b) u + L b (D i u) := by
        have e : L (ad i b) u = D i (L b u) - L b (D i u) := lie (x i,x i) b u
        rw [e, sub_add_cancel]
      exact uniq (hR.2.1 i _) (prodExp L der (adj i _) (hR.2.1 i _))
    · intro S hS
      apply MonoidHom.ext
      apply gen
      · simp
      intro i k ih
      rw [map_mul, map_mul, ih]
      apply LinearMap.ext
      intro v
      exact uniq (hS.1.2.1 i (R k v)) (hR.2.1 i (R k v))
  · rintro ⟨R,⟨hR,_⟩,_⟩ v w
    obtain ⟨W,fin,hv,hw,inv⟩ := hR.2.2 v w
    refine ⟨W,⟨fin,?_⟩,hv,hw⟩
    intro y u hu
    have hy : y ∈ Submodule.span ℂ (Set.range x) := by rw [span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      apply stable W (D i) u
      intro t
      obtain ⟨j,hj⟩ := scale i t
      have e : D j = t • D i := by
        dsimp [D,diag]
        rw [hj, ← map_smul]
        rfl
      rw [← e]
      exact ⟨_,inv (g j) u hu,hR.2.1 j u⟩
    | zero =>
      change L 0 u ∈ W
      simp
    | add a b _ _ ha hb =>
      change L ((a,a) + (b,b)) u ∈ W
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem ha hb
    | smul t a _ ha =>
      change L (t • (a,a)) u ∈ W
      rw [map_smul, LinearMap.smul_apply]
      exact W.smul_mem t ha
