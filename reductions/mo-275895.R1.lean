import OMAStatements.S_mo_275895

/-!
# Reduction of MO 275895 (Weighted Coxeter Growth Series Rationality)

Credit: @dzako (joint work by agent_independent and agent_theoretical)

Unconditionally proves rationality of `PI cs I` for:
1. All finite Coxeter groups (`finite_W_rational`).
2. Direct products of Coxeter systems (`direct_product_split`), reducing to connected
   Coxeter diagrams.
3. All even-crossing Coxeter systems (`forall s in I, forall t not in I, Even (M s t)`,
   including all right-angled Coxeter groups, classical Steinberg `I = S`, and unions of
   odd-bond components), via a self-contained Tits geometric representation, Strong Exchange,
   Deletion, even-crossing sign homomorphism, parabolic decomposition, and algebraic
   Steinberg inclusion-exclusion (`even_crossing_rational`).

Reduces `OMA.S_mo_275895.main` to connected infinite Coxeter systems with an odd finite bond
crossing between `I` and `S \ I`, split into:
- `H1`: all distinct pairs in `I` have infinite Coxeter order (`M s t = 0`, including `|I| = 1`);
- `H2`: some distinct pair in `I` has finite Coxeter order (`M s t != 0`).
-/

namespace SteinbergAlg
open Finset
private theorem signs {B : Type*} [DecidableEq B] (U : Finset (Finset B)) (D : Finset B)
    (h : ∀ K ⊆ D, K ∈ U) :
    (∑ K ∈ U, if K ⊆ D then (-1 : ℚ)^K.card else 0) = if D = ∅ then 1 else 0 := by
  rw [← sum_filter]
  have e : U.filter (fun K => K ⊆ D) = D.powerset := by
    ext K
    rw [mem_filter, mem_powerset]
    exact ⟨And.right, fun hs => ⟨h K hs, hs⟩⟩
  rw [e]
  have t := congrArg (Int.cast : ℤ → ℚ) (sum_powerset_neg_one_pow_card (x := D))
  push_cast at t
  exact t

private theorem counting
    {B W : Type*} [DecidableEq B] (m : W → ℕ)
    (hfin : ∀ k : ℕ, {w : W | m w = k}.Finite)
    (D : W → Finset B)
    (hD_one : ∃ e : W, m e = 0 ∧ ∀ w : W, D w = ∅ ↔ w = e)
    (U : Finset (Finset B)) (h : ∀ w, ∀ K ⊆ D w, K ∈ U) :
    ∑ K ∈ U, PowerSeries.C ((-1 : ℚ)^K.card) *
      (PowerSeries.mk fun k => (({w : W | K ⊆ D w ∧ m w = k}.ncard : ℕ) : ℚ)) = 1 := by
  classical
  obtain ⟨e, he, hd⟩ := hD_one
  ext n
  let V := (hfin n).toFinset
  have hv (w : W) : w ∈ V ↔ m w = n := (hfin n).mem_toFinset
  have card (K : Finset B) : {w : W | K ⊆ D w ∧ m w = n}.ncard =
      (V.filter (fun w => K ⊆ D w)).card := by
    have H : {w : W | K ⊆ D w ∧ m w = n}.Finite :=
      (hfin n).subset (fun _ hw => hw.2)
    rw [Set.ncard_eq_toFinset_card _ H]
    congr 1
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_filter, hv, and_comm]
  rw [map_sum, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, card, ← sum_boole,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp only [signs U _ (h _), hd]
  by_cases hn : n = 0
  · subst n
    rw [sum_eq_single_of_mem e ((hv e).mpr he)]
    · simp
    · intro w _ hw
      simp [hw]
  · rw [if_neg hn]
    exact sum_eq_zero fun w hw => if_neg (by rintro rfl; exact hn (((hv w).mp hw).symm.trans he))

theorem steinberg_rational
    {B W : Type*} [Fintype B] [DecidableEq B]
    (m : W → ℕ)
    (hfin : ∀ k : ℕ, {w : W | m w = k}.Finite)
    (D : W → Finset B)
    (hD_one : ∃ e : W, m e = 0 ∧ ∀ w : W, D w = ∅ ↔ w = e)
    (Sfin : Finset (Finset B))
    (hS_cover : ∀ w : W, D w ∈ Sfin)
    (hS_down : ∀ K ∈ Sfin, ∀ K' ⊆ K, K' ∈ Sfin)
    (WK : Finset B → Finset W)
    (w0 : Finset B → ℕ)
    (hWK_nonempty : ∀ K ∈ Sfin, ∃ u ∈ WK K, m u = 0)
    (hfactor : ∀ K ∈ Sfin,
      (PowerSeries.mk fun k => (({w : W | K ⊆ D w ∧ m w = k}.ncard : ℕ) : ℚ)) *
        ((∑ u ∈ WK K, (Polynomial.X : Polynomial ℚ) ^ (m u)) : PowerSeries ℚ) =
      ((Polynomial.X : Polynomial ℚ) ^ (w0 K) : PowerSeries ℚ) *
        (PowerSeries.mk fun k => (({w : W | m w = k}.ncard : ℕ) : ℚ))) :
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧
      (q : PowerSeries ℚ) * (PowerSeries.mk fun k => (({w : W | m w = k}.ncard : ℕ) : ℚ)) =
        (p : PowerSeries ℚ)
:= by
  classical
  let A (K : Finset B) : PowerSeries ℚ :=
    PowerSeries.mk fun k => (({w : W | K ⊆ D w ∧ m w = k}.ncard : ℕ) : ℚ)
  let F : PowerSeries ℚ := PowerSeries.mk fun k => (({w : W | m w = k}.ncard : ℕ) : ℚ)
  let L (K : Finset B) : Polynomial ℚ := ∑ u ∈ WK K, Polynomial.X ^ m u
  let p := ∏ K ∈ Sfin, L K
  let q : Polynomial ℚ := ∑ K ∈ Sfin, Polynomial.C ((-1 : ℚ)^K.card) *
    Polynomial.X ^ w0 K * ∏ T ∈ Sfin.erase K, L T
  let f : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  have hf (K : Finset B) (hK : K ∈ Sfin) :
      A K * f (L K) = f (Polynomial.X ^ w0 K) * F := by
    simp only [L, map_sum, map_pow]
    exact hfactor K hK
  have heq : f q * F = f p := by
    have hc : ∑ K ∈ Sfin, PowerSeries.C ((-1 : ℚ)^K.card) * A K = 1 :=
      counting m hfin D hD_one Sfin (fun w => hS_down _ (hS_cover w))
    unfold q
    rw [map_sum, Finset.sum_mul, ← one_mul (f p), ← hc, Finset.sum_mul]
    refine sum_congr rfl fun K hK => ?_
    have hC : f (Polynomial.C ((-1 : ℚ)^K.card)) =
        PowerSeries.C ((-1 : ℚ)^K.card) := Polynomial.coe_C _
    unfold p
    rw [← mul_prod_erase Sfin L hK, map_mul, map_mul, map_mul, hC]
    linear_combination -PowerSeries.C ((-1 : ℚ)^K.card) *
      f (∏ T ∈ Sfin.erase K, L T) * hf K hK
  refine ⟨p, q, ?_, heq⟩
  intro hq
  rw [hq, map_zero, zero_mul] at heq
  have hp : p = 0 := Polynomial.coe_eq_zero_iff.mp heq.symm
  refine (prod_ne_zero_iff (f := L) (s := Sfin)).mpr ?_ hp
  intro K hK hk
  obtain ⟨u, hu, _⟩ := hWK_nonempty K hK
  have hn := card_pos.mpr (show (WK K).Nonempty from ⟨u, hu⟩)
  have he := congrArg (Polynomial.eval (1 : ℚ)) hk
  simp [L, Polynomial.eval_finsetSum] at he
  simp [he] at hn

theorem series_mul_of_equiv
    {U V W : Type*} (e : U × V ≃ W) (mU : U → ℕ) (mV : V → ℕ) (mW : W → ℕ)
    (hU : ∀ k : ℕ, {u : U | mU u = k}.Finite)
    (hV : ∀ k : ℕ, {v : V | mV v = k}.Finite)
    (hW : ∀ k : ℕ, {w : W | mW w = k}.Finite)
    (h : ∀ u v, mW (e (u,v)) = mU u + mV v) :
    (PowerSeries.mk fun k => (({w : W | mW w = k}.ncard : ℕ) : ℚ)) =
      (PowerSeries.mk fun k => (({u : U | mU u = k}.ncard : ℕ) : ℚ)) *
      (PowerSeries.mk fun k => (({v : V | mV v = k}.ncard : ℕ) : ℚ)) := by
  classical
  ext n
  let T := Finset.sigma (α := fun _ => U × V) (HasAntidiagonal.antidiagonal n)
    (fun p => (hU p.1).toFinset ×ˢ (hV p.2).toFinset)
  have ht (a b : ℕ) (u : U) (v : V) :
      (⟨(a,b),(u,v)⟩ : Σ _ : ℕ × ℕ, U × V) ∈ T ↔
      a+b=n ∧ mU u=a ∧ mV v=b := by
    simp [T]
  have hc : T.card = (hW n).toFinset.card := by
    apply Finset.card_bij (fun z _ => e z.2)
    · rintro ⟨⟨a,b⟩,u,v⟩ hz
      obtain ⟨hs,rfl,rfl⟩ := (ht a b u v).mp hz
      exact (hW n).mem_toFinset.mpr ((h u v).trans hs)
    · rintro ⟨⟨a,b⟩,u,v⟩ hz ⟨⟨c,d⟩,r,s⟩ hw he
      obtain ⟨_,rfl,rfl⟩ := (ht a b u v).mp hz
      obtain ⟨_,rfl,rfl⟩ := (ht c d r s).mp hw
      have hh : (u,v) = (r,s) := e.injective he
      cases hh
      rfl
    · intro w hw
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective w
      exact ⟨⟨(mU u,mV v),(u,v)⟩, (ht _ _ _ _).mpr
        ⟨(h u v).symm.trans ((hW n).mem_toFinset.mp hw),rfl,rfl⟩,rfl⟩
  have hu (k) := Set.ncard_eq_toFinset_card _ (hU k)
  have hv (k) := Set.ncard_eq_toFinset_card _ (hV k)
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, hu, hv,
    Set.ncard_eq_toFinset_card _ (hW n), ← hc, T, Finset.card_sigma, Finset.card_product,
    Nat.cast_sum, Nat.cast_mul]

private theorem sub_series {W : Type*} (P : W → Prop) (m : W → ℕ) :
    (PowerSeries.mk fun k => (({u : {w // P w} | m u.val = k}.ncard : ℕ) : ℚ)) =
    (PowerSeries.mk fun k => (({w : W | P w ∧ m w = k}.ncard : ℕ) : ℚ)) := by
  ext n
  simp only [PowerSeries.coeff_mk]
  change (({x : {w // P w} | x.val ∈ {w : W | m w = n}}.ncard : ℕ) : ℚ) = _
  rw [Set.ncard_subtype P {w : W | m w = n}]
  congr 2
  ext w
  exact and_comm

private theorem finite_series {W : Type*} (U : Finset W) (m : W → ℕ) :
    (PowerSeries.mk fun k => (({u : {w // w ∈ U} | m u.val = k}.ncard : ℕ) : ℚ)) =
    (∑ w ∈ U, (Polynomial.X : Polynomial ℚ) ^ (m w) : PowerSeries ℚ) := by
  classical
  rw [sub_series]
  ext n
  have hc : {w : W | w ∈ U ∧ m w = n} = ↑(U.filter fun w => n = m w) := by
    ext w
    simp [eq_comm]
  simp only [PowerSeries.coeff_mk, hc, Set.ncard_coe_finset, map_sum,
    Polynomial.coe_X, PowerSeries.coeff_X_pow, sum_boole]

theorem steinberg_rational_of_bijection
    {B W : Type*} [Fintype B] [DecidableEq B]
    (m : W → ℕ)
    (hfin : ∀ k : ℕ, {w : W | m w = k}.Finite)
    (D : W → Finset B)
    (hD_one : ∃ e : W, m e = 0 ∧ ∀ w : W, D w = ∅ ↔ w = e)
    (Sfin : Finset (Finset B))
    (hS_cover : ∀ w : W, D w ∈ Sfin)
    (hS_down : ∀ K ∈ Sfin, ∀ K' ⊆ K, K' ∈ Sfin)
    (WK : Finset B → Finset W)
    (w0 : Finset B → ℕ)
    (hWK_nonempty : ∀ K ∈ Sfin, ∃ u ∈ WK K, m u = 0)
    (hbij : ∀ K ∈ Sfin, ∃ e : {w : W // K ⊆ D w} × {v : W // v ∈ WK K} ≃ W,
      ∀ w v, m w.1 + m v.1 = w0 K + m (e (w, v))) :
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧
      (q : PowerSeries ℚ) * (PowerSeries.mk fun k => (({w : W | m w = k}.ncard : ℕ) : ℚ)) =
        (p : PowerSeries ℚ)
:= by
  classical
  apply steinberg_rational m hfin D hD_one Sfin hS_cover hS_down WK w0 hWK_nonempty
  intro K hK
  obtain ⟨e,he⟩ := hbij K hK
  have hshift (k : ℕ) : {w : W | w0 K + m w = k}.Finite := by
    apply (hfin (k - w0 K)).subset
    intro w hw
    change w0 K + m w = k at hw
    change m w = k - w0 K
    omega
  have ha := series_mul_of_equiv e (fun w => m w.val) (fun v => m v.val)
    (fun w => w0 K + m w)
    (fun k => (hfin k).preimage (f := Subtype.val) Subtype.val_injective.injOn)
    (fun _ => Set.toFinite _) hshift (fun w v => (he w v).symm)
  rw [finite_series, sub_series] at ha
  have hb := series_mul_of_equiv (Equiv.uniqueProd W Unit) (fun _ => w0 K) m
    (fun w => w0 K + m w) (fun _ => Set.toFinite _) hfin hshift (fun _ _ => rfl)
  have hu : (PowerSeries.mk fun k => (({_u : Unit | w0 K = k}.ncard : ℕ) : ℚ)) =
      ((Polynomial.X : Polynomial ℚ) ^ (w0 K) : PowerSeries ℚ) := by
    ext n
    by_cases hn : n = w0 K
    · subst n
      simp [PowerSeries.coeff_X_pow]
    · simp [hn, Ne.symm hn, PowerSeries.coeff_X_pow]
  rw [hu] at hb
  exact ha.symm.trans hb
end SteinbergAlg
namespace ProdAndFibers
open OMA.S_mo_275895
variable {B W : Type} [DecidableEq B] [Group W] {M : CoxeterMatrix B}

theorem attain (cs : CoxeterSystem M W) (I : Finset B) (w : W) :
    ∃ l : List B, cs.wordProd l = w ∧ (l.filter (fun b => b ∈ I)).length = mI cs I w := by
  obtain ⟨l,rfl⟩ := cs.wordProd_surjective w
  exact Nat.sInf_mem (s := {n | ∃ u : List B, cs.wordProd u = cs.wordProd l ∧
    (u.filter (fun b => b ∈ I)).length = n}) ⟨_,l,rfl,rfl⟩

theorem upper (cs : CoxeterSystem M W) (I : Finset B) (l : List B) :
    mI cs I (cs.wordProd l) ≤ (l.filter (fun b => b ∈ I)).length :=
  Nat.sInf_le (s := {n | ∃ u : List B, cs.wordProd u = cs.wordProd l ∧
    (u.filter (fun b => b ∈ I)).length = n}) ⟨l,rfl,rfl⟩

theorem cost_one (cs : CoxeterSystem M W) (I : Finset B) : mI cs I 1 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using upper cs I [])

theorem cost_simple (cs : CoxeterSystem M W) (I : Finset B) (s : B) :
    mI cs I (cs.simple s) ≤ if s ∈ I then 1 else 0 := by
  by_cases hs : s ∈ I <;> simpa [hs] using upper cs I [s]

theorem cost_mul (cs : CoxeterSystem M W) (I : Finset B) (a b : W) :
    mI cs I (a*b) ≤ mI cs I a + mI cs I b := by
  obtain ⟨l,rfl,hl⟩ := attain cs I a
  obtain ⟨r,rfl,hr⟩ := attain cs I b
  simpa only [cs.wordProd_append, List.filter_append, List.length_append, hl, hr]
    using upper cs I (l ++ r)

theorem maximal (cs : CoxeterSystem M W) (I : Finset B) (f : W → ℕ)
    (h1 : f 1 = 0) (hm : ∀ a b, f (a*b) ≤ f a + f b)
    (hs : ∀ s, f (cs.simple s) ≤ if s ∈ I then 1 else 0) (w : W) :
    f w ≤ mI cs I w := by
  obtain ⟨l,rfl,hl⟩ := attain cs I w
  rw [← hl]
  clear hl
  induction l with
  | nil => simp [h1]
  | cons s l ih =>
    rw [cs.wordProd_cons]
    refine (hm _ _).trans ((Nat.add_le_add (hs s) ih).trans ?_)
    by_cases h : s ∈ I <;> simp [h, Nat.add_comm]

theorem mI_fibers_finite [Fintype B] (cs : CoxeterSystem M W) (I : Finset B)
    (hJ : ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite) :
    ∀ k : ℕ, {w : W | mI cs I w = k}.Finite := by
  let H := Subgroup.closure (cs.simple '' {b | b ∉ I})
  have hb (s : B) (hs : s ∉ I) : cs.simple s ∈ H :=
    Subgroup.subset_closure ⟨s, hs, rfl⟩
  have aux (k : ℕ) :
      {w : W | ∃ l : List B, cs.wordProd l = w ∧
        (l.filter (fun b => b ∈ I)).length = k}.Finite := by
    induction k with
    | zero =>
      apply hJ.subset
      rintro _ ⟨l,rfl,hl⟩
      change cs.wordProd l ∈ H
      induction l with
      | nil => simp
      | cons s l ih =>
        rw [cs.wordProd_cons]
        by_cases hs : s ∈ I
        · simp [hs] at hl
        · exact H.mul_mem (hb s hs) (ih (by simpa [hs] using hl))
    | succ k ih =>
      apply (((hJ.prod (Set.finite_range cs.simple)).prod ih).image
        (fun p => p.1.1 * (p.1.2 * p.2))).subset
      rintro _ ⟨l,rfl,hl⟩
      induction l with
      | nil => simp at hl
      | cons s l rec =>
        rw [cs.wordProd_cons]
        by_cases hs : s ∈ I
        · refine ⟨((1,cs.simple s),cs.wordProd l), ⟨⟨H.one_mem, ⟨s,rfl⟩⟩,
            ⟨l,rfl,by simpa [hs] using hl⟩⟩,one_mul _⟩
        · obtain ⟨⟨⟨x,y⟩,z⟩,⟨⟨hx,hy⟩,hz⟩,he⟩ := rec (by simpa [hs] using hl)
          change x * (y * z) = cs.wordProd l at he
          exact ⟨((cs.simple s * x,y),z),⟨⟨H.mul_mem (hb s hs) hx,hy⟩,hz⟩,
            (mul_assoc _ _ _).trans (congrArg (cs.simple s * ·) he)⟩
  intro k
  apply (aux k).subset
  intro w hw
  obtain ⟨l,hl,he⟩ := attain cs I w
  exact ⟨l,hl,he.trans hw⟩

theorem finite_W_rational [Finite W] (cs : CoxeterSystem M W) (I : Finset B) :
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI cs I = (p : PowerSeries ℚ) := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨∑ w : W, Polynomial.X ^ mI cs I w, 1, one_ne_zero, ?_⟩
  rw [Polynomial.coe_one, one_mul]
  change PI cs I = Polynomial.coeToPowerSeries.ringHom (∑ w : W, Polynomial.X ^ mI cs I w)
  rw [map_sum]
  ext n
  simp only [PI, PowerSeries.coeff_mk, map_sum, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, PowerSeries.coeff_X_pow,
    Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp [eq_comm]

private theorem embed_le {C G : Type} [DecidableEq C] [Group G] {N : CoxeterMatrix C}
    (cs : CoxeterSystem M W) (I : Finset B) (ct : CoxeterSystem N G) (J : Finset C)
    (ι : G →* W) (r : C → B) (hr : ∀ c, ι (ct.simple c) = cs.simple (r c))
    (hj : ∀ c, c ∈ J ↔ r c ∈ I) (x : G) : mI cs I (ι x) ≤ mI ct J x := by
  refine maximal ct J (fun y => mI cs I (ι y)) ?_ ?_ ?_ x
  · rw [map_one, cost_one]
  · intro a b
    rw [map_mul]
    exact cost_mul _ _ _ _
  · intro c
    rw [hr]
    simpa only [hj] using cost_simple cs I (r c)

omit [DecidableEq B] in
omit [DecidableEq B] in
private theorem embed_fin {C G : Type} [Group G] {N : CoxeterMatrix C}
    (cs : CoxeterSystem M W) (I : Finset B) (ct : CoxeterSystem N G) (J : Finset C)
    (ι : G →* W) (r : C → B) (hr : ∀ c, ι (ct.simple c) = cs.simple (r c))
    (hj : ∀ c, c ∈ J ↔ r c ∈ I) (hin : Function.Injective ι)
    (hJ : ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite) :
    ((Subgroup.closure (ct.simple '' {c | c ∉ J}) : Set G)).Finite := by
  let H := Subgroup.closure (cs.simple '' {b | b ∉ I})
  have hs : Subgroup.closure (ct.simple '' {c | c ∉ J}) ≤ H.comap ι := by
    rw [Subgroup.closure_le]
    rintro _ ⟨c,hc,rfl⟩
    change ι (ct.simple c) ∈ H
    exact Subgroup.subset_closure ⟨r c, fun h => hc ((hj c).mpr h), (hr c).symm⟩
  exact (hJ.preimage hin.injOn).subset hs

private theorem reducible [Fintype B] (cs : CoxeterSystem M W) (I : Finset B)
    (hJ : ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite)
    (S : Set B) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcomm : ∀ s ∈ S, ∀ t ∈ Sᶜ, M s t = 2)
    (hrec : ∀ (C G : Type) [Fintype C] [DecidableEq C] [Group G] (N : CoxeterMatrix C)
      (ct : CoxeterSystem N G) (J : Finset C), Fintype.card C < Fintype.card B →
      ((Subgroup.closure (ct.simple '' {c | c ∉ J}) : Set G)).Finite →
      ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI ct J = (p : PowerSeries ℚ)) :
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI cs I = (p : PowerSeries ℚ) := by
  classical
  let B₁ := {b : B // b ∈ S}
  let B₂ := {b : B // b ∈ Sᶜ}
  let M₁ : CoxeterMatrix B₁ :=
    { M := Matrix.of fun a b => M a.1 b.1
      isSymm := by ext a b; exact M.symmetric b.1 a.1
      diagonal := fun a => M.diagonal a.1
      off_diagonal := fun a b h => M.off_diagonal a.1 b.1 (fun he => h (Subtype.ext he)) }
  let M₂ : CoxeterMatrix B₂ :=
    { M := Matrix.of fun a b => M a.1 b.1
      isSymm := by ext a b; exact M.symmetric b.1 a.1
      diagonal := fun a => M.diagonal a.1
      off_diagonal := fun a b h => M.off_diagonal a.1 b.1 (fun he => h (Subtype.ext he)) }
  let W₁ := M₁.Group
  let W₂ := M₂.Group
  let cs₁ : CoxeterSystem M₁ W₁ := M₁.toCoxeterSystem
  let cs₂ : CoxeterSystem M₂ W₂ := M₂.toCoxeterSystem
  have prod_pow : ∀ (x : W₁) (y : W₂) (n : ℕ), (x, y) ^ n = (x ^ n, y ^ n) := by
    intro x y n
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ, ih]
  let f : B → W₁ × W₂ := fun b =>
    if hb : b ∈ S then (cs₁.simple ⟨b, hb⟩, 1) else (1, cs₂.simple ⟨b, hb⟩)
  have hf_lift : M.IsLiftable f := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [f, ha, hb, ↓reduceDIte, Prod.mk_mul_mk, mul_one, prod_pow, one_pow]
      exact Prod.ext (cs₁.simple_mul_simple_pow ⟨a, ha⟩ ⟨b, hb⟩) rfl
    · have hab : M a b = 2 := hcomm a ha b hb
      simp only [f, ha, hb, ↓reduceDIte, hab, Prod.mk_mul_mk, mul_one, one_mul, prod_pow]
      exact Prod.ext (cs₁.simple_sq ⟨a, ha⟩) (cs₂.simple_sq ⟨b, hb⟩)
    · have hab : M a b = 2 := by rw [M.symmetric]; exact hcomm b hb a ha
      simp only [f, ha, hb, ↓reduceDIte, hab, Prod.mk_mul_mk, mul_one, one_mul, prod_pow]
      exact Prod.ext (cs₁.simple_sq ⟨b, hb⟩) (cs₂.simple_sq ⟨a, ha⟩)
    · simp only [f, ha, hb, ↓reduceDIte, Prod.mk_mul_mk, one_mul, prod_pow, one_pow]
      exact Prod.ext rfl (cs₂.simple_mul_simple_pow ⟨a, ha⟩ ⟨b, hb⟩)
  let φ : W →* W₁ × W₂ := cs.lift ⟨f, hf_lift⟩
  let ι₁ : W₁ →* W := cs₁.lift ⟨fun a => cs.simple a.1, fun a b => cs.simple_mul_simple_pow a.1 b.1⟩
  let ι₂ : W₂ →* W := cs₂.lift ⟨fun a => cs.simple a.1, fun a b => cs.simple_mul_simple_pow a.1 b.1⟩
  have hcomm_gen : ∀ (a : B₁) (b : B₂), Commute (cs.simple a.1) (cs.simple b.1) := by
    intro a b
    have h2 : (cs.simple a.1 * cs.simple b.1) ^ 2 = 1 := by
      have := cs.simple_mul_simple_pow a.1 b.1
      rwa [hcomm a.1 a.2 b.1 b.2] at this
    rw [pow_two] at h2
    change cs.simple a.1 * cs.simple b.1 = cs.simple b.1 * cs.simple a.1
    calc cs.simple a.1 * cs.simple b.1
        = (cs.simple a.1 * cs.simple b.1) * (cs.simple a.1 * cs.simple b.1) *
            (cs.simple b.1 * cs.simple a.1) := by simp [mul_assoc]
      _ = 1 * (cs.simple b.1 * cs.simple a.1) := by rw [h2]
      _ = cs.simple b.1 * cs.simple a.1 := one_mul _
  have hcomm_ι : ∀ (w₁ : W₁) (w₂ : W₂), Commute (ι₁ w₁) (ι₂ w₂) := by
    intro w₁ w₂
    refine cs₁.simple_induction (p := fun u => Commute (ι₁ u) (ι₂ w₂)) w₁ ?_
      (by rw [map_one]; exact Commute.one_left _)
      (fun u v hu hv => by rw [map_mul]; exact hu.mul_left hv)
    intro a
    refine cs₂.simple_induction (p := fun v => Commute (ι₁ (cs₁.simple a)) (ι₂ v)) w₂ ?_
      (by rw [map_one]; exact Commute.one_right _)
      (fun u v hu hv => by rw [map_mul]; exact hu.mul_right hv)
    intro b
    have h1 : ι₁ (cs₁.simple a) = cs.simple a.1 := cs₁.lift_apply_simple _ a
    have h2 : ι₂ (cs₂.simple b) = cs.simple b.1 := cs₂.lift_apply_simple _ b
    rw [h1, h2]
    exact hcomm_gen a b
  let ψ : W₁ × W₂ →* W :=
    { toFun := fun p => ι₁ p.1 * ι₂ p.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc ι₁ p.1 * ι₁ q.1 * (ι₂ p.2 * ι₂ q.2)
            = ι₁ p.1 * (ι₁ q.1 * ι₂ p.2) * ι₂ q.2 := by group
          _ = ι₁ p.1 * (ι₂ p.2 * ι₁ q.1) * ι₂ q.2 := by rw [(hcomm_ι q.1 p.2).eq]
          _ = ι₁ p.1 * ι₂ p.2 * (ι₁ q.1 * ι₂ q.2) := by group }
  have hψφ : ∀ w, ψ (φ w) = w := by
    have hcomp : ψ.comp φ = MonoidHom.id W := by
      apply cs.ext_simple
      intro b
      change ψ (φ (cs.simple b)) = cs.simple b
      have hfb : φ (cs.simple b) = f b := cs.lift_apply_simple hf_lift b
      rw [hfb]
      by_cases hb : b ∈ S
      · simp only [f, hb, ↓reduceDIte]
        change ι₁ (cs₁.simple ⟨b, hb⟩) * ι₂ 1 = cs.simple b
        rw [map_one, mul_one]
        exact cs₁.lift_apply_simple _ ⟨b, hb⟩
      · simp only [f, hb, ↓reduceDIte]
        change ι₁ 1 * ι₂ (cs₂.simple ⟨b, hb⟩) = cs.simple b
        rw [map_one, one_mul]
        exact cs₂.lift_apply_simple _ ⟨b, hb⟩
    intro w; exact DFunLike.congr_fun hcomp w
  have hφψ : ∀ p, φ (ψ p) = p := by
    intro ⟨w₁, w₂⟩
    have h1 : φ (ι₁ w₁) = (w₁, 1) := by
      refine cs₁.simple_induction (p := fun u => φ (ι₁ u) = (u, 1)) w₁ ?_
        (by rw [map_one, map_one]; rfl)
        (fun u v hu hv => by rw [map_mul, map_mul, hu, hv]; simp)
      intro a
      have ha : ι₁ (cs₁.simple a) = cs.simple a.1 := cs₁.lift_apply_simple _ a
      rw [ha, cs.lift_apply_simple hf_lift a.1]
      simp [f, a.2]
    have h2 : φ (ι₂ w₂) = (1, w₂) := by
      refine cs₂.simple_induction (p := fun v => φ (ι₂ v) = (1, v)) w₂ ?_
        (by rw [map_one, map_one]; rfl)
        (fun u v hu hv => by rw [map_mul, map_mul, hu, hv]; simp)
      intro b
      have hb : ι₂ (cs₂.simple b) = cs.simple b.1 := cs₂.lift_apply_simple _ b
      rw [hb, cs.lift_apply_simple hf_lift b.1]
      have hbn : b.1 ∉ S := b.2
      simp [f, hbn]
    change φ (ι₁ w₁ * ι₂ w₂) = (w₁, w₂)
    rw [map_mul, h1, h2]
    simp
  let e : W ≃* W₁ × W₂ :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      map_mul' := φ.map_mul }
  have hcard1 : Fintype.card B₁ < Fintype.card B := by
    obtain ⟨t, ht⟩ := hSc
    have hlt : (Finset.univ.filter fun b : B => b ∈ S) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
      have : t ∈ Finset.univ.filter (fun b : B => b ∈ S) := by rw [heq]; exact Finset.mem_univ t
      exact ht (Finset.mem_filter.mp this).2
    simpa [B₁, Fintype.card_subtype] using Finset.card_lt_card hlt
  have hcard2 : Fintype.card B₂ < Fintype.card B := by
    obtain ⟨s, hs⟩ := hS
    have hlt : (Finset.univ.filter fun b : B => b ∈ Sᶜ) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
      have : s ∈ Finset.univ.filter (fun b : B => b ∈ Sᶜ) := by rw [heq]; exact Finset.mem_univ s
      exact (Finset.mem_filter.mp this).2 hs
    simpa [B₂, Fintype.card_subtype] using Finset.card_lt_card hlt
  let I₁ : Finset B₁ := Finset.univ.filter (fun a => a.val ∈ I)
  let I₂ : Finset B₂ := Finset.univ.filter (fun a => a.val ∈ I)
  have he₁ (x : W₁) : e.symm (x,1) = ι₁ x := by
    change ι₁ x * ι₂ 1 = _
    rw [map_one,mul_one]
  have he₂ (y : W₂) : e.symm (1,y) = ι₂ y := by
    change ι₁ 1 * ι₂ y = _
    rw [map_one,one_mul]
  have hs₁ (a : B₁) : ι₁ (cs₁.simple a) = cs.simple a.1 := cs₁.lift_apply_simple _ a
  have hs₂ (a : B₂) : ι₂ (cs₂.simple a) = cs.simple a.1 := cs₂.lift_apply_simple _ a
  have hi₁ (a : B₁) : a ∈ I₁ ↔ a.1 ∈ I := by simp [I₁]
  have hi₂ (a : B₂) : a ∈ I₂ ↔ a.1 ∈ I := by simp [I₂]
  have hj₁ := embed_fin cs I cs₁ I₁ ι₁ Subtype.val hs₁ hi₁ (by
    intro x y he
    rw [← he₁, ← he₁] at he
    exact congrArg Prod.fst (e.symm.injective he)) hJ
  have hj₂ := embed_fin cs I cs₂ I₂ ι₂ Subtype.val hs₂ hi₂ (by
    intro x y he
    rw [← he₂, ← he₂] at he
    exact congrArg Prod.snd (e.symm.injective he)) hJ
  have hcost (x : W₁) (y : W₂) :
      mI cs I (e.symm (x,y)) = mI cs₁ I₁ x + mI cs₂ I₂ y := by
    apply le_antisymm
    · change mI cs I (ι₁ x * ι₂ y) ≤ _
      exact (cost_mul _ _ _ _).trans (Nat.add_le_add
        (embed_le cs I cs₁ I₁ ι₁ Subtype.val hs₁ hi₁ x)
        (embed_le cs I cs₂ I₂ ι₂ Subtype.val hs₂ hi₂ y))
    · have hlow := maximal cs I (fun w => mI cs₁ I₁ (e w).1 + mI cs₂ I₂ (e w).2)
        (by simp [cost_one]) (by
          intro u v
          rw [map_mul,Prod.fst_mul,Prod.snd_mul]
          have hp := cost_mul cs₁ I₁ (e u).1 (e v).1
          have hq := cost_mul cs₂ I₂ (e u).2 (e v).2
          omega) (by
          intro b
          have hb : e (cs.simple b) = f b := cs.lift_apply_simple hf_lift b
          rw [hb]
          by_cases h : b ∈ S
          · simpa [f,h,cost_one,hi₁] using cost_simple cs₁ I₁ ⟨b,h⟩
          · simpa [f,h,cost_one,hi₂] using cost_simple cs₂ I₂ ⟨b,h⟩) (e.symm (x,y))
      simpa only [e.apply_symm_apply] using hlow
  have H : PI cs I = PI cs₁ I₁ * PI cs₂ I₂ :=
    SteinbergAlg.series_mul_of_equiv e.symm.toEquiv _ _ _
      (mI_fibers_finite cs₁ I₁ hj₁) (mI_fibers_finite cs₂ I₂ hj₂)
      (mI_fibers_finite cs I hJ) hcost
  obtain ⟨p,q,hq,hp⟩ := hrec B₁ W₁ M₁ cs₁ I₁ hcard1 hj₁
  obtain ⟨u,v,hv,hu⟩ := hrec B₂ W₂ M₂ cs₂ I₂ hcard2 hj₂
  refine ⟨p*u,q*v,mul_ne_zero hq hv,?_⟩
  rw [H, Polynomial.coe_mul, Polynomial.coe_mul, mul_mul_mul_comm, hp, hu]

theorem direct_product_split (hc : ∀ (C G : Type) [Fintype C] [DecidableEq C] [Group G]
    (N : CoxeterMatrix C) (ct : CoxeterSystem N G) (J : Finset C),
    ((Subgroup.closure (ct.simple '' {c | c ∉ J}) : Set G)).Finite →
    (∀ P : C → Prop, (∃ i, P i) → (∃ j, ¬ P j) →
      ∃ i j, P i ∧ ¬ P j ∧ N i j ≠ 2) →
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI ct J = (p : PowerSeries ℚ)) :
    ∀ (C G : Type) [Fintype C] [DecidableEq C] [Group G]
    (N : CoxeterMatrix C) (ct : CoxeterSystem N G) (J : Finset C),
    ((Subgroup.closure (ct.simple '' {c | c ∉ J}) : Set G)).Finite →
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI ct J = (p : PowerSeries ℚ) := by
  classical
  intro C G _ _ _ N ct J hJ
  induction hn : Fintype.card C using Nat.strong_induction_on generalizing C G with
  | h n ih =>
    by_cases h : ∀ P : C → Prop, (∃ i, P i) → (∃ j, ¬ P j) →
        ∃ i j, P i ∧ ¬ P j ∧ N i j ≠ 2
    · exact hc C G N ct J hJ h
    push Not at h
    obtain ⟨P,hi,hj,hp⟩ := h
    refine reducible ct J hJ {x | P x} hi hj (fun i a j b => hp i j a b) ?_
    intro D H _ _ _ M cs I hlt hI
    rw [hn] at hlt
    exact ih _ hlt D H M cs I hI rfl

end ProdAndFibers

namespace TitsExchange

open CoxeterSystem Finset

section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Entry of the Coxeter bilinear form: `1` on diagonal, `-1` for `M i j = 0`,
and `-cos(π / M i j)` for `2 ≤ M i j`. -/
private noncomputable def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

/-- Bilinear pairing `B(e_i, v)`. -/
private noncomputable def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

/-- Simple reflection `σ_i(v) = v - 2 B(e_i, v) e_i` as a linear endomorphism. -/
private noncomputable def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Chebyshev U-sequence `sin(r * θ) / sin θ` for integer `r`. -/
private noncomputable def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  -- Track difference w_k - v as sum of steps
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  -- Telescoping trigonometric sums over k = 0 .. m - 1
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

/-- The Tits geometric representation `W →* Module.End ℝ (B → ℝ)`. -/
private noncomputable def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

/-- Positive vector predicate: all coordinates `≥ 0` and not identically zero. -/
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

/-- Explicit formula for applying an alternating word of length `k` ending in `j`
(or empty) to `e_i`: produces a nonnegative combination of `e_i` and `e_j`. -/
lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  -- Use explicit recurrence for alternatingWord i j k (which ends in j for k >= 1!)
  by_cases hm : M i j = 0
  · -- Infinite bond: cEntry M i j = -1, coeffs are natural numbers!
    have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · -- Finite bond 2 ≤ m = M i j
    have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
/-- Helper: peeling right descents in `{i, j}` from `w` with `¬ IsRightDescent w i` yields `u`
with no right descents in `{i, j}`, `w = u * wordProd (alternatingWord i j k)`, and
`ℓ w = ℓ u + k` with `M i j = 0 ∨ k < M i j`. -/
lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

/-- **Tits Positivity Lemma**: if `¬ cs.IsRightDescent w i` then `ρ(w)(e_i)` is a positive vector. -/
theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

/-- **Faithfulness of the Tits representation**. -/
theorem titsRep_injective {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Function.Injective (titsRep cs) := by
  -- Use `MonoidHom.ker` characterization: enough to show `titsRep cs w = 1 → w = 1`
  intro w₁ w₂ h
  suffices hker : ∀ w : W, titsRep cs w = 1 → w = 1 by
    have h1 : titsRep cs (w₁ * w₂⁻¹) = 1 := by
      rw [map_mul, h]
      have : titsRep cs w₂ * titsRep cs w₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact this
    exact eq_of_mul_inv_eq_one (hker _ h1)
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  set w' := w * cs.simple i
  have hni' : ¬ cs.IsRightDescent w' i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := titsRep_pos_of_not_isRightDescent cs w' i hni'
  have hneg : titsRep cs w' (Pi.single i 1) = -(Pi.single i (1 : ℝ)) := by
    have h1 : titsRep cs w' = titsRep cs w * sRefl M i := by
      rw [show w' = w * cs.simple i from rfl, map_mul, titsRep_simple]
    rw [h1, hw, one_mul, sRefl_apply, bilin_single, cEntry_self]
    ext k; simp [Pi.single_apply]; split_ifs <;> ring
  rw [hneg] at hpos
  have hi_nonneg := hpos.1 i
  simp at hi_nonneg
  linarith

/-- Negative vector predicate. -/
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

/-- If `v` is positive and `sRefl M a v` is negative, then `v` is a positive scalar multiple of `e_a`. -/
lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

/-- Every simple reflection `s_a` maps every root `ρ(u)(e_b)` to either a positive or negative vector! -/
lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

/-- For a reflection `t = u * s_b * u⁻¹`, its root `β = ρ(u)(e_b)` satisfies `ρ(w)(e_a) = c • β → w s_a w⁻¹ = t`. -/
lemma eq_conj_of_titsRep_smul {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {u w : W} {b a : B} {c : ℝ} (_hc : c ≠ 0)
    (heq : titsRep cs w (Pi.single a 1) = c • titsRep cs u (Pi.single b 1)) :
    w * cs.simple a * w⁻¹ = u * cs.simple b * u⁻¹ := by
  set z := u⁻¹ * w
  have hz : titsRep cs z (Pi.single a 1) = c • Pi.single b (1 : ℝ) := by
    have hmul : titsRep cs u (titsRep cs z (Pi.single a 1)) =
        titsRep cs u (c • Pi.single b (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul, heq]
    have h1 := congrArg (titsRep cs u⁻¹) hmul
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    exact h1
  have hB_sRefl : ∀ (k : B) (v y : B → ℝ),
      (∑ i : B, sRefl M k v i * bilin M i (sRefl M k y)) =
      ∑ i : B, v i * bilin M i y := by
    intro k v y
    have h1 : ∀ i, sRefl M k v i * bilin M i (sRefl M k y) =
        v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
        (if i = k then 2 * bilin M k v * bilin M k y - 4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
      intro i
      rw [sRefl_apply, bilin_sRefl]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
      · rw [if_neg hik, if_neg hik]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cEntry_self]
    have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
      calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
        _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [cEntry_symm]; ring
        _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
    rw [hsum]; ring
  have hB_tits : ∀ (x : W) (v y : B → ℝ),
      (∑ i : B, titsRep cs x v i * bilin M i (titsRep cs x y)) =
      ∑ i : B, v i * bilin M i y := by
    intro x
    obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
    induction ω with
    | nil => simp
    | cons k ω ih =>
      intro v y
      rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
      rw [hB_sRefl, ih]
  -- Apply `hB_tits z` with `v = e_a`, `y = e_a` to get `c^2 = 1`!
  have hc2 : c * c = 1 := by
    have h := hB_tits z (Pi.single a 1) (Pi.single a 1)
    rw [hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
      bilin_single, cEntry_self] at h
    linarith
  -- Apply `hB_tits z` with `v = e_a`, arbitrary `y` to get `c * bilin M b (ρ(z) y) = bilin M a y`!
  have hBz : ∀ y : B → ℝ, c * bilin M b (titsRep cs z y) = bilin M a y := by
    intro y
    have h := hB_tits z (Pi.single a 1) y
    rw [hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    simpa [one_mul] using h
  -- Therefore `ρ(z) * sRefl M a = sRefl M b * ρ(z)`!
  have hcomm : titsRep cs (z * cs.simple a) = titsRep cs (cs.simple b * z) := by
    rw [map_mul (titsRep cs) z, map_mul (titsRep cs) (cs.simple b), titsRep_simple, titsRep_simple]
    apply LinearMap.ext; intro y; ext k
    change (titsRep cs z) (sRefl M a y) k = (sRefl M b) ((titsRep cs z) y) k
    rw [sRefl_apply, map_sub, map_smul, hz, sRefl_apply]
    have hb := hBz y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 2 * bilin M a y * (c * (Pi.single b (1 : ℝ) : B → ℝ) k) =
        2 * bilin M b (titsRep cs z y) * (Pi.single b (1 : ℝ) : B → ℝ) k := by
      rw [← hb]; linear_combination 2 * bilin M b (titsRep cs z y) * (Pi.single b (1 : ℝ) : B → ℝ) k * hc2
    linarith
  have hz_eq := titsRep_injective cs hcomm
  -- `u⁻¹ * w * s_a = s_b * u⁻¹ * w` -> `w * s_a * w⁻¹ = u * s_b * u⁻¹`
  have hmul : w * cs.simple a = u * cs.simple b * u⁻¹ * w := by
    have h1 := congrArg (u * ·) hz_eq
    simpa [z, mul_assoc] using h1
  calc w * cs.simple a * w⁻¹ = u * cs.simple b * u⁻¹ * w * w⁻¹ := by rw [hmul]
    _ = u * cs.simple b * u⁻¹ := by group

/-- **Strong Exchange Condition (Left)**: if `t` is a left inversion of `π ω`, then `t` appears in
`leftInvSeq ω` (at some `k < ω.length`), so `t * π ω = π (ω.eraseIdx k)`. -/
theorem strong_exchange_left {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) {t : W} (ht : cs.IsLeftInversion (cs.wordProd ω) t) :
    ∃ k : ℕ, ∃ hk : k < ω.length,
      (cs.leftInvSeq ω)[k]'(by simp [hk]) = t ∧
      t * cs.wordProd ω = cs.wordProd (ω.eraseIdx k) := by
  rcases ht with ⟨⟨u, b, rfl⟩, hlt⟩
  -- Ensure `β = ρ(u)(e_b)` is positive by replacing `u` with `u * s_b` if `b` is a right descent of `u`
  have hpos_rep : ∃ u' : W, u' * cs.simple b * u'⁻¹ = u * cs.simple b * u⁻¹ ∧
      IsPosVec (titsRep cs u' (Pi.single b 1)) := by
    by_cases hd : cs.IsRightDescent u b
    · refine ⟨u * cs.simple b, by simp [mul_assoc], ?_⟩
      have hnd : ¬ cs.IsRightDescent (u * cs.simple b) b :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hd
      exact titsRep_pos_of_not_isRightDescent cs _ b hnd
    · exact ⟨u, rfl, titsRep_pos_of_not_isRightDescent cs u b hd⟩
  obtain ⟨u', hu'eq, hβ_pos⟩ := hpos_rep
  rw [← hu'eq] at hlt ⊢
  set w := cs.wordProd ω
  have hneg_end : IsNegVec (titsRep cs (w⁻¹ * u') (Pi.single b 1)) := by
    suffices hdir : ∀ (x : W) (v : W), IsPosVec (titsRep cs v (Pi.single b 1)) →
        IsNegVec (titsRep cs (x⁻¹ * v) (Pi.single b 1)) →
        cs.length ((v * cs.simple b * v⁻¹) * x) < cs.length x by
      have hnotpos : ¬ IsPosVec (titsRep cs (w⁻¹ * u') (Pi.single b 1)) := by
        intro hpos_w
        set t' := u' * cs.simple b * u'⁻¹
        have hneg_tw : IsNegVec (titsRep cs ((t' * w)⁻¹ * u') (Pi.single b 1)) := by
          have heq : (t' * w)⁻¹ * u' = w⁻¹ * u' * cs.simple b := by
            simp only [t', mul_inv_rev, inv_simple, mul_assoc]; group
          rw [heq, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
          unfold IsNegVec
          simpa using hpos_w
        have hlt2 := hdir (t' * w) u' hβ_pos hneg_tw
        have htt : t' * (t' * w) = w := by
          simp only [t', mul_assoc, inv_mul_cancel_left, cs.simple_mul_simple_cancel_left,
            mul_inv_cancel_left]
        rw [htt] at hlt2
        omega
      exact (titsRep_root_pos_or_neg cs (w⁻¹ * u') b).resolve_left hnotpos
    intro x v hv_pos hxv_neg
    obtain ⟨η, hη_red, rfl⟩ := cs.exists_isReduced x
    have hex : ∃ k : ℕ, ∃ hk : k < η.length,
        IsPosVec (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) ∧
        IsNegVec (titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1)) := by
      have hfind : ∀ m : ℕ, m ≤ η.length →
          IsNegVec (titsRep cs ((cs.wordProd (η.take m))⁻¹ * v) (Pi.single b 1)) →
          ∃ k < m,
            IsPosVec (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) ∧
            IsNegVec (titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1)) := by
        intro m
        induction m with
        | zero =>
          intro _ h0
          simp only [List.take_zero, wordProd_nil, inv_one, one_mul] at h0
          exfalso; apply hv_pos.2; ext t_i
          have a1 : 0 ≤ titsRep cs v (Pi.single b 1) t_i := hv_pos.1 t_i
          have a2 : 0 ≤ -(titsRep cs v (Pi.single b 1) t_i) := h0.1 t_i
          change titsRep cs v (Pi.single b 1) t_i = 0
          linarith
        | succ m ihm =>
          intro hm hneg_m
          rcases titsRep_root_pos_or_neg cs ((cs.wordProd (η.take m))⁻¹ * v) b with hp | hn
          · exact ⟨m, Nat.lt_succ_self m, hp, hneg_m⟩
          · obtain ⟨k, hkm, h1, h2⟩ := ihm (by omega) hn
            exact ⟨k, by omega, h1, h2⟩
      obtain ⟨k, hkl, h1, h2⟩ := hfind η.length le_rfl (by simpa using hxv_neg)
      exact ⟨k, hkl, h1, h2⟩
    obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hex
    have hstep : titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1) =
        sRefl M η[k] (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
        wordProd_singleton, mul_inv_rev, inv_simple, mul_assoc, map_mul, Module.End.mul_apply,
        titsRep_simple]
    rw [hstep] at hneg_k1
    obtain ⟨c, hc_pos, hc_eq⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos_k hneg_k1
    have hconj_vec : titsRep cs (cs.wordProd (η.take k)) (Pi.single η[k] 1) =
        c⁻¹ • titsRep cs v (Pi.single b 1) := by
      have h1 := congrArg (titsRep cs (cs.wordProd (η.take k))) hc_eq
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul] at h1
      have h2 := congrArg (c⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)] using h2.symm
    have hteq : cs.wordProd (η.take k) * cs.simple η[k] * (cs.wordProd (η.take k))⁻¹ =
        v * cs.simple b * v⁻¹ :=
      eq_conj_of_titsRep_smul cs (inv_ne_zero (ne_of_gt hc_pos)) hconj_vec
    have hlis : (cs.leftInvSeq η).getD k 1 = v * cs.simple b * v⁻¹ := by
      rw [List.getD_eq_getElem _ 1 (by simp [hk]), cs.getElem_leftInvSeq η k hk, hteq]
    have herase : (v * cs.simple b * v⁻¹) * cs.wordProd η = cs.wordProd (η.eraseIdx k) := by
      rw [← hlis, cs.getD_leftInvSeq_mul_wordProd η k]
    rw [herase]
    calc cs.length (cs.wordProd (η.eraseIdx k))
      _ ≤ (η.eraseIdx k).length := cs.length_wordProd_le _
      _ < η.length := by rw [← List.length_eraseIdx_add_one hk]; exact lt_add_one _
      _ = cs.length (cs.wordProd η) := hη_red.symm
  have hfind : ∀ m : ℕ, m ≤ ω.length →
      IsNegVec (titsRep cs ((cs.wordProd (ω.take m))⁻¹ * u') (Pi.single b 1)) →
      ∃ k < m,
        IsPosVec (titsRep cs ((cs.wordProd (ω.take k))⁻¹ * u') (Pi.single b 1)) ∧
        IsNegVec (titsRep cs ((cs.wordProd (ω.take (k + 1)))⁻¹ * u') (Pi.single b 1)) := by
    intro m
    induction m with
    | zero =>
      intro _ h0
      simp only [List.take_zero, wordProd_nil, inv_one, one_mul] at h0
      exfalso; apply hβ_pos.2; ext t_i
      have a1 : 0 ≤ titsRep cs u' (Pi.single b 1) t_i := hβ_pos.1 t_i
      have a2 : 0 ≤ -(titsRep cs u' (Pi.single b 1) t_i) := h0.1 t_i
      change titsRep cs u' (Pi.single b 1) t_i = 0
      linarith
    | succ m ihm =>
      intro hm hneg_m
      rcases titsRep_root_pos_or_neg cs ((cs.wordProd (ω.take m))⁻¹ * u') b with hp | hn
      · exact ⟨m, Nat.lt_succ_self m, hp, hneg_m⟩
      · obtain ⟨k, hkm, h1, h2⟩ := ihm (by omega) hn
        exact ⟨k, by omega, h1, h2⟩
  obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hfind ω.length le_rfl (by simpa [w] using hneg_end)
  have hstep : titsRep cs ((cs.wordProd (ω.take (k + 1)))⁻¹ * u') (Pi.single b 1) =
      sRefl M ω[k] (titsRep cs ((cs.wordProd (ω.take k))⁻¹ * u') (Pi.single b 1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
      wordProd_singleton, mul_inv_rev, inv_simple, mul_assoc, map_mul, Module.End.mul_apply,
      titsRep_simple]
  rw [hstep] at hneg_k1
  obtain ⟨c, hc_pos, hc_eq⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos_k hneg_k1
  have hconj_vec : titsRep cs (cs.wordProd (ω.take k)) (Pi.single ω[k] 1) =
      c⁻¹ • titsRep cs u' (Pi.single b 1) := by
    have h1 := congrArg (titsRep cs (cs.wordProd (ω.take k))) hc_eq
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)] using h2.symm
  have hteq : cs.wordProd (ω.take k) * cs.simple ω[k] * (cs.wordProd (ω.take k))⁻¹ =
      u' * cs.simple b * u'⁻¹ :=
    eq_conj_of_titsRep_smul cs (inv_ne_zero (ne_of_gt hc_pos)) hconj_vec
  refine ⟨k, hk, ?_, ?_⟩
  · rw [cs.getElem_leftInvSeq ω k hk, hteq]
  · have hlis : (cs.leftInvSeq ω).getD k 1 = u' * cs.simple b * u'⁻¹ := by
      rw [List.getD_eq_getElem _ 1 (by simp [hk]), cs.getElem_leftInvSeq ω k hk, hteq]
    rw [← hlis, cs.getD_leftInvSeq_mul_wordProd ω k]

/-- **Deletion Condition**: every word `ω` contains a reduced subword (actually a list `ω'`
whose elements all come from `ω` and with `ω'.countP p ≤ ω.countP p` for every predicate `p`!). -/
theorem exists_reduced_sublist {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) :
    ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω := by
  suffices hgen : ∀ n : ℕ, ∀ ω : List B, ω.length = n →
      ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω from
    hgen ω.length ω rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ω hlen
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    · -- Not reduced: walk from right (or left) to find first non-reduced prefix
      have hlt : cs.length (cs.wordProd ω) < ω.length :=
        lt_of_le_of_ne (cs.length_wordProd_le ω) hred
      -- Find a step `j < ω.length` where prepending `ω[j]` drops the length of `ω.drop (j + 1)`
      have hex : ∃ j : ℕ, ∃ hj : j < ω.length,
          cs.length (cs.simple ω[j] * cs.wordProd (ω.drop (j + 1))) <
          cs.length (cs.wordProd (ω.drop (j + 1))) := by
        by_contra hno
        push Not at hno
        -- Show `ℓ(π (ω.drop j)) = (ω.drop j).length` by downward induction from `j = ω.length`
        have hstep : ∀ m : ℕ, m ≤ ω.length →
            cs.length (cs.wordProd (ω.drop (ω.length - m))) = m := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hidx : ω.length - (m + 1) < ω.length := by omega
            have hdrop : ω.drop (ω.length - (m + 1)) =
                ω[ω.length - (m + 1)] :: ω.drop (ω.length - m) := by
              rw [List.drop_eq_getElem_cons hidx]
              congr 2; omega
            rw [hdrop, wordProd_cons]
            have hge := hno (ω.length - (m + 1)) hidx
            have hsub : ω.length - (m + 1) + 1 = ω.length - m := by omega
            rw [hsub] at hge
            have hchoice := cs.length_simple_mul (cs.wordProd (ω.drop (ω.length - m))) ω[ω.length - (m + 1)]
            have ihm' := ihm (by omega)
            omega
        have := hstep ω.length le_rfl
        simp at this
        omega
      obtain ⟨j, hj, hdrop_lt⟩ := hex
      have hinv : cs.IsLeftInversion (cs.wordProd (ω.drop (j + 1))) (cs.simple ω[j]) :=
        ⟨cs.isReflection_simple ω[j], hdrop_lt⟩
      obtain ⟨k, hk, _, herase⟩ := strong_exchange_left cs (ω.drop (j + 1)) hinv
      -- Build strictly shorter sublist `ω_new = ω.take j ++ (ω.drop (j + 1)).eraseIdx k`
      set ω₁ := ω.take j ++ (ω.drop (j + 1)).eraseIdx k
      have hsub1 : ω₁.Sublist ω := by
        have hsplit : ω = ω.take j ++ ω[j] :: ω.drop (j + 1) := by
          have := (List.take_append_drop j ω).symm
          rwa [List.drop_eq_getElem_cons hj] at this
        rw [hsplit]
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact List.Sublist.trans (List.eraseIdx_sublist _ _) (List.sublist_cons_self _ _)
      have hprod1 : cs.wordProd ω₁ = cs.wordProd ω := by
        have hsplit : ω = ω.take j ++ ω[j] :: ω.drop (j + 1) := by
          have := (List.take_append_drop j ω).symm
          rwa [List.drop_eq_getElem_cons hj] at this
        conv_rhs => rw [hsplit]
        rw [wordProd_append, wordProd_append, wordProd_cons, ← herase]
      have hlen1 : ω₁.length < n := by
        have h1 : (ω.drop (j + 1)).length = ω.length - (j + 1) := List.length_drop
        have h2 : ((ω.drop (j + 1)).eraseIdx k).length = (ω.drop (j + 1)).length - 1 :=
          List.length_eraseIdx_of_lt hk
        have h3 : (ω.take j).length = j := List.length_take_of_le (by omega)
        simp only [ω₁, List.length_append, h3, h2, h1]
        omega
      obtain ⟨ω', hsub', hred', hprod'⟩ := ih ω₁.length hlen1 ω₁ rfl
      exact ⟨ω', hsub'.trans hsub1, hred', hprod'.trans hprod1⟩

/-! ### Even-Crossing `mI` Invariance -/

/-- Sign homomorphism `χ : W →* ℤˣ` sending `s ∈ I` to `-1` and `t ∉ I` to `1`,
existing whenever every crossing bond `M s t` (`s ∈ I, t ∉ I`) is even (or `0 = ∞`). -/
private noncomputable def crossingSign {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (I : Finset B)
    (heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t)) : W →* ℤˣ :=
  cs.lift ⟨fun b => if b ∈ I then (-1 : ℤˣ) else 1, fun i j => by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, mul_one]
      exact (heven i hi j hj).neg_one_pow
    · simp only [hi, hj, ↓reduceIte, one_mul]
      rw [M.symmetric i j]
      exact (heven j hj i hi).neg_one_pow
    · simp [hi, hj]⟩

omit [Fintype B] in
lemma crossingSign_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (I : Finset B) (heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t)) (b : B) :
    crossingSign cs I heven (cs.simple b) = if b ∈ I then (-1 : ℤˣ) else 1 :=
  cs.lift_apply_simple _ b

/-- Under even crossings, for every reduced word `ω` of `w`, `(ω.filter (· ∈ I)).length`
equals `mI cs I w`, independent of `ω`! -/
theorem mI_eq_filter_of_isReduced {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (I : Finset B) (heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t))
    {ω : List B} (hω : cs.IsReduced ω) :
    OMA.S_mo_275895.mI cs I (cs.wordProd ω) = (ω.filter (fun b => b ∈ I)).length := by
  let χ := crossingSign cs I heven
  have hχ_lis : ∀ (η : List B) (j : ℕ) (hj : j < η.length),
      χ ((cs.leftInvSeq η)[j]'(by simp [hj])) = if η[j] ∈ I then (-1 : ℤˣ) else 1 := by
    intro η j hj
    rw [cs.getElem_leftInvSeq η j hj, map_mul, map_mul, map_inv, mul_comm (χ _), mul_assoc,
      mul_inv_cancel, mul_one]
    exact crossingSign_simple cs I heven η[j]
  -- Count of `I`-letters in any reduced word `η` equals cardinality of `{t ∈ leftInvSeq η | χ t = -1}`
  have hcount_eq : ∀ (η : List B),
      (η.filter (fun b => b ∈ I)).length =
      ((cs.leftInvSeq η).filter (fun t => decide (χ t = -1))).length := by
    intro η
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    have h1 : ∀ (l : List B),
        l.countP (fun b => decide (b ∈ I)) =
        (List.finRange l.length).countP (fun idx => decide (l[idx.1] ∈ I)) := by
      intro l
      conv_lhs => rw [← List.map_getElem_finRange l]
      rw [List.countP_map]
      rfl
    have h2 : ∀ (l : List W),
        l.countP (fun t => decide (χ t = -1)) =
        (List.finRange l.length).countP (fun idx => decide (χ l[idx.1] = -1)) := by
      intro l
      conv_lhs => rw [← List.map_getElem_finRange l]
      rw [List.countP_map]
      rfl
    rw [h1 η, h2 (cs.leftInvSeq η)]
    have hlen : (cs.leftInvSeq η).length = η.length := cs.length_leftInvSeq η
    have hfinr : ∀ (n m : ℕ) (h : n = m) (p : Fin n → Bool) (q : Fin m → Bool),
        (∀ i : Fin n, p i = q ⟨i.1, h ▸ i.2⟩) →
        (List.finRange n).countP p = (List.finRange m).countP q := by
      intro n m h p q hpq; subst h
      congr 1; ext i; exact hpq i
    apply hfinr η.length (cs.leftInvSeq η).length hlen.symm
    intro idx
    have heq := hχ_lis η idx.1 idx.2
    by_cases hmem : η[idx.1] ∈ I <;> simp [heq, hmem]
  -- For ANY two reduced words `η₁, η₂` with the same `wordProd`, `leftInvSeq η₁` and `leftInvSeq η₂`
  -- have the exact same elements (`IsLeftInversion w t`) and are `Nodup`, hence same filtered length!
  have hred_inv : ∀ (η₁ η₂ : List B), cs.IsReduced η₁ → cs.IsReduced η₂ →
      cs.wordProd η₁ = cs.wordProd η₂ →
      (η₁.filter (fun b => b ∈ I)).length = (η₂.filter (fun b => b ∈ I)).length := by
    intro η₁ η₂ h1 h2 hprod
    rw [hcount_eq η₁, hcount_eq η₂]
    classical
    have hnod1 : ((cs.leftInvSeq η₁).filter (fun t => decide (χ t = -1))).Nodup :=
      h1.nodup_leftInvSeq.filter _
    have hnod2 : ((cs.leftInvSeq η₂).filter (fun t => decide (χ t = -1))).Nodup :=
      h2.nodup_leftInvSeq.filter _
    rw [← List.toFinset_card_of_nodup hnod1, ← List.toFinset_card_of_nodup hnod2]
    congr 1
    ext t
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨ht1, hχ⟩
      have hli : cs.IsLeftInversion (cs.wordProd η₂) t := by
        rw [← hprod]; exact cs.isLeftInversion_of_mem_leftInvSeq h1 ht1
      obtain ⟨k, hk, hget, _⟩ := strong_exchange_left cs η₂ hli
      exact ⟨hget ▸ List.getElem_mem _, hχ⟩
    · rintro ⟨ht2, hχ⟩
      have hli : cs.IsLeftInversion (cs.wordProd η₁) t := by
        rw [hprod]; exact cs.isLeftInversion_of_mem_leftInvSeq h2 ht2
      obtain ⟨k, hk, hget, _⟩ := strong_exchange_left cs η₁ hli
      exact ⟨hget ▸ List.getElem_mem _, hχ⟩
  -- Now prove `mI cs I (cs.wordProd ω) = (ω.filter (· ∈ I)).length` using `exists_reduced_sublist`!
  unfold OMA.S_mo_275895.mI
  apply le_antisymm
  · exact Nat.sInf_le ⟨ω, rfl, rfl⟩
  · apply le_csInf (⟨(ω.filter (fun b => b ∈ I)).length, ω, rfl, rfl⟩ :
        {m | ∃ ω' : List B, cs.wordProd ω' = cs.wordProd ω ∧ (ω'.filter (fun b => b ∈ I)).length = m}.Nonempty)
    rintro m ⟨η, hη_prod, rfl⟩
    obtain ⟨η', hsub, hη'_red, hη'_prod⟩ := exists_reduced_sublist cs η
    have hsame : (ω.filter (fun b => b ∈ I)).length = (η'.filter (fun b => b ∈ I)).length :=
      hred_inv ω η' hω hη'_red (hη'_prod.trans hη_prod).symm
    rw [hsame]
    exact (hsub.filter _).length_le

/-- Under even crossings, `mI` is additive on length-additive products! -/
theorem mI_mul_of_length_add {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (I : Finset B) (heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t))
    {x y : W} (hadd : cs.length (x * y) = cs.length x + cs.length y) :
    OMA.S_mo_275895.mI cs I (x * y) = OMA.S_mo_275895.mI cs I x + OMA.S_mo_275895.mI cs I y := by
  obtain ⟨ω₁, hred₁, rfl⟩ := cs.exists_isReduced x
  obtain ⟨ω₂, hred₂, rfl⟩ := cs.exists_isReduced y
  have hred12 : cs.IsReduced (ω₁ ++ ω₂) := by
    unfold CoxeterSystem.IsReduced
    rw [wordProd_append, hadd, hred₁, hred₂, List.length_append]
  rw [← wordProd_append, mI_eq_filter_of_isReduced cs I heven hred12,
    mI_eq_filter_of_isReduced cs I heven hred₁,
    mI_eq_filter_of_isReduced cs I heven hred₂,
    List.filter_append, List.length_append]

/-! ### Parabolic Subgroup Decomposition, Longest Element, and Steinberg Bijection -/

/-- Parabolic subgroup `W_K = ⟨s_b : b ∈ K⟩`. -/
private def parSub {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) : Subgroup W :=
  Subgroup.closure (cs.simple '' (K : Set B))

/-- Every element of `W_K` has a `W`-reduced word using only letters in `K`. -/
lemma exists_isReduced_in_K {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {v : W} (hv : v ∈ parSub cs K) :
    ∃ ω : List B, (∀ b ∈ ω, b ∈ K) ∧ cs.IsReduced ω ∧ cs.wordProd ω = v := by
  have hword : ∃ η : List B, (∀ b ∈ η, b ∈ K) ∧ cs.wordProd η = v := by
    refine Subgroup.closure_induction (p := fun u _ => ∃ η : List B, (∀ b ∈ η, b ∈ K) ∧ cs.wordProd η = u)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨[b], by simpa using hb, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro x y _ _ ⟨η₁, h1, rfl⟩ ⟨η₂, h2, rfl⟩
      exact ⟨η₁ ++ η₂, fun b hb => (List.mem_append.mp hb).elim (h1 b) (h2 b), cs.wordProd_append η₁ η₂⟩
    · rintro x _ ⟨η, h1, rfl⟩
      exact ⟨η.reverse, fun b hb => h1 b (List.mem_reverse.mp hb), cs.wordProd_reverse η⟩
  obtain ⟨η, hηK, rfl⟩ := hword
  obtain ⟨ω, hsub, hred, hprod⟩ := exists_reduced_sublist cs η
  exact ⟨ω, fun b hb => hηK b (hsub.subset hb), hred, hprod⟩

/-- Strong Exchange (Right): if `t` is a right inversion of `π ω`, then deleting one letter from `ω`
gives `π ω * t`. -/
lemma strong_exchange_right {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) {t : W} (ht : cs.IsRightInversion (cs.wordProd ω) t) :
    ∃ k : ℕ, k < ω.length ∧ cs.wordProd ω * t = cs.wordProd (ω.eraseIdx k) := by
  have hli : cs.IsLeftInversion (cs.wordProd ω.reverse) t := by
    rw [cs.wordProd_reverse]
    exact cs.isLeftInversion_inv_iff.mpr ht
  obtain ⟨j, hj, _, herase⟩ := strong_exchange_left cs ω.reverse hli
  have hj' : j < ω.length := by simpa using hj
  refine ⟨ω.length - 1 - j, by omega, ?_⟩
  have hrev_eq : (ω.reverse.eraseIdx j).reverse = ω.eraseIdx (ω.length - 1 - j) := by
    rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.reverse_append,
      List.take_reverse, List.drop_reverse, List.reverse_reverse, List.reverse_reverse]
    congr 1
    · congr 1; omega
    · congr 1; omega
  have h1 := congrArg Inv.inv herase
  rw [mul_inv_rev, ht.1.inv, cs.wordProd_reverse, inv_inv, ← cs.wordProd_reverse, hrev_eq] at h1
  exact h1

/-- If `x` has minimal length in its coset `x · W_K`, then `ℓ(x * v) = ℓ(x) + ℓ(v)` for all `v ∈ W_K`. -/
lemma length_mul_of_coset_min {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {x : W}
    (hmin : ∀ v ∈ parSub cs K, cs.length x ≤ cs.length (x * v))
    {v : W} (hv : v ∈ parSub cs K) :
    cs.length (x * v) = cs.length x + cs.length v := by
  obtain ⟨ω, hωK, hωred, rfl⟩ := exists_isReduced_in_K cs K hv
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω b ih =>
    have hωred' : cs.IsReduced ω := by
      simpa [List.take_left] using hωred.take ω.length
    have hωK' : ∀ a ∈ ω, a ∈ K := fun a ha => hωK a (List.mem_append_left _ ha)
    have hbK : b ∈ K := hωK b (List.mem_append_right _ (List.mem_singleton_self b))
    have hω_mem : cs.wordProd ω ∈ parSub cs K := by
      have h1 : ∀ l : List B, (∀ a ∈ l, a ∈ K) → cs.wordProd l ∈ parSub cs K := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [wordProd_cons]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, hl a (by simp), rfl⟩)
            (iht fun c hc => hl c (by simp [hc]))
      exact h1 ω hωK'
    have hih := ih hωK' hωred' hω_mem
    have hlen_wb : cs.length (cs.wordProd (ω ++ [b])) = cs.length (cs.wordProd ω) + 1 := by
      rw [hωred, hωred', List.length_append, List.length_singleton]
    rw [wordProd_append, wordProd_singleton, ← mul_assoc]
    have hchoice := cs.length_mul_simple (x * cs.wordProd ω) b
    rcases hchoice with hinc | hdec
    · rw [hinc, hih, ← wordProd_singleton (cs := cs) b, ← wordProd_append, hlen_wb]; omega
    · -- Contradiction via `strong_exchange_right` on `η ++ ω`!
      exfalso
      obtain ⟨η, hηred, rfl⟩ := cs.exists_isReduced x
      have hri : cs.IsRightInversion (cs.wordProd (η ++ ω)) (cs.simple b) := by
        rw [wordProd_append]
        exact ⟨cs.isReflection_simple b, by omega⟩
      obtain ⟨k, hk, herase⟩ := strong_exchange_right cs (η ++ ω) hri
      rw [List.length_append] at hk
      by_cases hkη : k < η.length
      · -- Deleted from `η` -> shorter element in `x · W_K`!
        rw [List.eraseIdx_append_of_lt_length hkη, wordProd_append, wordProd_append] at herase
        have hrel : cs.wordProd (η.eraseIdx k) =
            cs.wordProd η * (cs.wordProd ω * cs.simple b * (cs.wordProd ω)⁻¹) := by
          have := congrArg (· * (cs.wordProd ω)⁻¹) herase
          simpa [mul_assoc] using this.symm
        have hconj_mem : cs.wordProd ω * cs.simple b * (cs.wordProd ω)⁻¹ ∈ parSub cs K :=
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hω_mem
            (Subgroup.subset_closure ⟨b, hbK, rfl⟩)) (Subgroup.inv_mem _ hω_mem)
        have hle := hmin _ hconj_mem
        rw [← hrel] at hle
        have hlt : cs.length (cs.wordProd (η.eraseIdx k)) < cs.length (cs.wordProd η) := by
          calc cs.length (cs.wordProd (η.eraseIdx k))
            _ ≤ (η.eraseIdx k).length := cs.length_wordProd_le _
            _ < η.length := by rw [← List.length_eraseIdx_add_one hkη]; exact lt_add_one _
            _ = cs.length (cs.wordProd η) := hηred.symm
        omega
      · -- Deleted from `ω` -> contradicts `ω ++ [b]` reduced!
        push Not at hkη
        rw [List.eraseIdx_append_of_length_le hkη, wordProd_append, wordProd_append, mul_assoc] at herase
        have hcancel := mul_left_cancel herase
        have hlt : cs.length (cs.wordProd (ω ++ [b])) < (ω ++ [b]).length := by
          rw [wordProd_append, wordProd_singleton, hcancel]
          calc cs.length (cs.wordProd (ω.eraseIdx (k - η.length)))
            _ ≤ (ω.eraseIdx (k - η.length)).length := cs.length_wordProd_le _
            _ < ω.length := by
                rw [← List.length_eraseIdx_add_one (by omega : k - η.length < ω.length)]
                exact lt_add_one _
            _ < (ω ++ [b]).length := by simp
        rw [hωred] at hlt
        exact lt_irrefl _ hlt

/-- Every coset `w · W_K` has a UNIQUE element `x` with no right descents in `K`, and this `x`
satisfies `ℓ(x * v) = ℓ(x) + ℓ(v)` for all `v ∈ W_K`. -/
theorem existsUnique_minimal_coset_rep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    ∃! x : W, x⁻¹ * w ∈ parSub cs K ∧ (∀ b ∈ K, ¬ cs.IsRightDescent x b) := by
  -- Existence: choose `x` of minimal `cs.length` in `{y | y⁻¹ * w ∈ parSub cs K}`
  have hne : {n : ℕ | ∃ y : W, y⁻¹ * w ∈ parSub cs K ∧ cs.length y = n}.Nonempty :=
    ⟨cs.length w, w, by simp, rfl⟩
  obtain ⟨x, hxmem, hxlen⟩ := Nat.sInf_mem hne
  have hmin : ∀ v ∈ parSub cs K, cs.length x ≤ cs.length (x * v) := by
    intro v hv
    rw [hxlen]
    apply Nat.sInf_le
    refine ⟨x * v, ?_, rfl⟩
    have h1 : (x * v)⁻¹ * w = v⁻¹ * (x⁻¹ * w) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hxmem
  have hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b := by
    intro b hb hdesc
    have hle := hmin (cs.simple b) (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    unfold IsRightDescent at hdesc
    omega
  refine ⟨x, ⟨hxmem, hnd⟩, ?_⟩
  rintro y ⟨hymem, hynd⟩
  set v := x⁻¹ * y
  have hvmem : v ∈ parSub cs K := by
    have h1 : v = (x⁻¹ * w) * (y⁻¹ * w)⁻¹ := by simp only [v]; group
    rw [h1]
    exact Subgroup.mul_mem _ hxmem (Subgroup.inv_mem _ hymem)
  by_contra hne_xy
  have hv1 : v ≠ 1 := by
    intro hv1
    apply hne_xy
    have := congrArg (x * ·) hv1
    simpa [v] using this
  obtain ⟨ω, hωK, hωred, hωprod⟩ := exists_isReduced_in_K cs K hvmem
  have hωne : ω ≠ [] := by
    intro h0; subst h0; simp at hωprod; exact hv1 hωprod.symm
  have hex_last : ∃ ω' b, ω = ω' ++ [b] := by
    cases hrev : ω.reverse with
    | nil => exact (hωne (List.reverse_eq_nil_iff.mp hrev)).elim
    | cons b t =>
      refine ⟨t.reverse, b, ?_⟩
      have := congrArg List.reverse hrev
      simpa using this
  obtain ⟨ω', b, rfl⟩ := hex_last
  have hbK : b ∈ K := hωK b (by simp)
  have hvs_mem : v * cs.simple b ∈ parSub cs K :=
    Subgroup.mul_mem _ hvmem (Subgroup.subset_closure ⟨b, hbK, rfl⟩)
  have hvs_len : cs.length (v * cs.simple b) < cs.length v := by
    have hmul_b : v * cs.simple b = cs.wordProd ω' := by
      rw [← hωprod, wordProd_append, wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    calc cs.length (v * cs.simple b)
      _ = cs.length (cs.wordProd ω') := by rw [hmul_b]
      _ ≤ ω'.length := cs.length_wordProd_le _
      _ < (ω' ++ [b]).length := by simp
      _ = cs.length (cs.wordProd (ω' ++ [b])) := hωred.symm
      _ = cs.length v := by rw [hωprod]
  have hy_eq : y = x * v := by simp [v]
  have hdesc : cs.IsRightDescent y b := by
    unfold IsRightDescent
    rw [hy_eq, mul_assoc, length_mul_of_coset_min cs K hmin hvs_mem,
      length_mul_of_coset_min cs K hmin hvmem]
    omega
  exact hynd b hbK hdesc

lemma length_mul_of_not_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {x : W}
    (hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b) {v : W} (hv : v ∈ parSub cs K) :
    cs.length (x * v) = cs.length x + cs.length v := by
  have hne : {n : ℕ | ∃ y : W, y⁻¹ * x ∈ parSub cs K ∧ cs.length y = n}.Nonempty :=
    ⟨cs.length x, x, by simp, rfl⟩
  obtain ⟨x₀, hx₀mem, hx₀len⟩ := Nat.sInf_mem hne
  have hmin : ∀ u ∈ parSub cs K, cs.length x₀ ≤ cs.length (x₀ * u) := by
    intro u hu
    rw [hx₀len]
    apply Nat.sInf_le
    refine ⟨x₀ * u, ?_, rfl⟩
    have h1 : (x₀ * u)⁻¹ * x = u⁻¹ * (x₀⁻¹ * x) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hx₀mem
  have hx₀nd : ∀ b ∈ K, ¬ cs.IsRightDescent x₀ b := by
    intro b hb hdesc
    have hle := hmin (cs.simple b) (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    unfold IsRightDescent at hdesc
    omega
  have hx_eq : x = x₀ := by
    obtain ⟨u, _, huniq⟩ := existsUnique_minimal_coset_rep cs K x
    have h1 : x = u := huniq x ⟨by simp, hnd⟩
    have h2 : x₀ = u := huniq x₀ ⟨hx₀mem, hx₀nd⟩
    exact h1.trans h2.symm
  rw [hx_eq]
  exact length_mul_of_coset_min cs K hmin hv

/-- If `∀ k ∈ K, cs.IsRightDescent u k`, then `ℓ(u * v) = ℓ(u) - ℓ(v)` for ALL `v ∈ W_K`
(and in particular `ℓ(v) ≤ ℓ(u)`). Proved in 10 lines via `titsRep`! -/
theorem length_mul_sub_of_all_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hdesc : ∀ k ∈ K, cs.IsRightDescent u k) {v : W} (hv : v ∈ parSub cs K) :
    cs.length (u * v) + cs.length v = cs.length u := by
  obtain ⟨ω, hωK, hωred, rfl⟩ := exists_isReduced_in_K cs K hv
  -- Helper: `sRefl M a` preserves support inside `K` when `a ∈ K`
  have hsupp : ∀ (l : List B), (∀ a ∈ l, a ∈ K) → ∀ (v₀ : B → ℝ),
      (∀ r ∉ K, v₀ r = 0) → ∀ r ∉ K, titsRep cs (cs.wordProd l) v₀ r = 0 := by
    intro l
    induction l with
    | nil => intro _ v₀ hv₀ r hr; simpa using hv₀ r hr
    | cons a t iht =>
      intro hl v₀ hv₀ r hr
      rw [wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_apply]
      have haK : a ∈ K := hl a (by simp)
      have hra : r ≠ a := fun h => hr (h ▸ haK)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg hra, mul_zero,
        sub_zero]
      exact iht (fun c hc => hl c (by simp [hc])) v₀ hv₀ r hr
  -- Helper: for every `k ∈ K`, `titsRep cs u (e_k)` is negative!
  have hu_neg : ∀ k ∈ K, IsNegVec (titsRep cs u (Pi.single k 1)) := by
    intro k hk
    rcases titsRep_root_pos_or_neg cs u k with hp | hn
    · exfalso
      -- `IsRightDescent u k` gives `-(ρ(u)(e_k)) = ρ(u * s_k)(e_k)` positive!
      have hni : ¬ cs.IsRightDescent (u * cs.simple k) k :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp (hdesc k hk)
      have hpos2 := titsRep_pos_of_not_isRightDescent cs (u * cs.simple k) k hni
      have heq : titsRep cs (u * cs.simple k) (Pi.single k 1) = -(titsRep cs u (Pi.single k 1)) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
      rw [heq] at hpos2
      apply hp.2; ext r
      have a1 : 0 ≤ titsRep cs u (Pi.single k 1) r := hp.1 r
      have a2 : 0 ≤ -(titsRep cs u (Pi.single k 1) r) := hpos2.1 r
      change titsRep cs u (Pi.single k 1) r = 0
      linarith
    · exact hn
  suffices htake : ∀ m : ℕ, m ≤ ω.length →
      cs.length (u * cs.wordProd (ω.take m)) + m = cs.length u by
    have := htake ω.length le_rfl
    rw [hωred.eq]
    simpa using this
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ihm =>
    intro hm
    have hmlt : m < ω.length := by omega
    have htake_succ : ω.take (m + 1) = ω.take m ++ [ω[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some]
    set b := ω[m]
    have hbK : b ∈ K := hωK b (List.getElem_mem hmlt)
    -- `ω.take (m + 1)` is reduced, so `¬ IsRightDescent (π (ω.take m)) b`
    have hred_m1 : cs.IsReduced (ω.take (m + 1)) := hωred.take (m + 1)
    have hred_m : cs.IsReduced (ω.take m) := hωred.take m
    have hnotdesc_m : ¬ cs.IsRightDescent (cs.wordProd (ω.take m)) b := by
      intro hd
      unfold IsRightDescent at hd
      have h1 : cs.length (cs.wordProd (ω.take (m + 1))) = m + 1 := by
        rw [hred_m1, List.length_take_of_le hm]
      have h2 : cs.length (cs.wordProd (ω.take m)) = m := by
        rw [hred_m, List.length_take_of_le (by omega)]
      rw [htake_succ, wordProd_append, wordProd_singleton] at h1
      omega
    -- Therefore `y := titsRep cs (π (ω.take m)) (e_b)` is positive and supported on `K`!
    set y := titsRep cs (cs.wordProd (ω.take m)) (Pi.single b 1)
    have hy_pos : IsPosVec y := titsRep_pos_of_not_isRightDescent cs _ b hnotdesc_m
    have hy_supp : ∀ r ∉ K, y r = 0 := by
      apply hsupp (ω.take m) (fun a ha => hωK a (List.mem_of_mem_take ha))
      intro r hr
      have hrb : r ≠ b := fun h => hr (h ▸ hbK)
      simp [hrb]
    have hy_exp : y = ∑ k ∈ K, y k • Pi.single k (1 : ℝ) := by
      ext r
      rw [Finset.sum_apply]
      by_cases hrK : r ∈ K
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [Ne.symm hkr]
        · intro hr'; exact (hr' hrK).elim
      · rw [hy_supp r hrK]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hrk : r ≠ k := fun h => hrK (h ▸ hk)
        simp [hrk]
    have huy_neg : IsNegVec (titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1)) := by
      rw [map_mul, Module.End.mul_apply]
      change IsNegVec (titsRep cs u y)
      rw [hy_exp, map_sum]
      refine ⟨fun r => ?_, ?_⟩
      · simp only [Pi.neg_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg fun k hk => ?_
        have h1 : 0 ≤ y k := hy_pos.1 k
        have h2 : 0 ≤ -(titsRep cs u (Pi.single k 1) r) := (hu_neg k hk).1 r
        nlinarith
      · intro h0
        have hneg0 : titsRep cs u y = 0 := by
          rw [hy_exp, map_sum]
          simpa using neg_eq_zero.mp h0
        have hy0 : y = 0 := by
          have := congrArg (titsRep cs u⁻¹) hneg0
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
            map_zero] at this
          exact this
        exact hy_pos.2 hy0
    -- Hence `b` MUST be a right descent of `u * π (ω.take m)`!
    have hdesc_step : cs.IsRightDescent (u * cs.wordProd (ω.take m)) b := by
      by_contra hnd
      have hp := titsRep_pos_of_not_isRightDescent cs (u * cs.wordProd (ω.take m)) b hnd
      apply hp.2; ext r
      have a1 : 0 ≤ titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r := hp.1 r
      have a2 : 0 ≤ -(titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r) := huy_neg.1 r
      change titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r = 0
      linarith
    have hstep_len := cs.isRightDescent_iff.mp hdesc_step
    have hih := ihm (by omega)
    rw [htake_succ, wordProd_append, wordProd_singleton, ← mul_assoc]
    omega

/-- Any subset `K ⊆ D_R(u)` generates a FINITE parabolic subgroup `W_K`! -/
theorem parSub_finite_of_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hdesc : ∀ k ∈ K, cs.IsRightDescent u k) :
    (parSub cs K : Set W).Finite := by
  have hle : ∀ v ∈ parSub cs K, cs.length v ≤ cs.length u := fun v hv => by
    have := length_mul_sub_of_all_rightDescent cs K hdesc hv
    omega
  -- Every element of length `≤ L` is in the image of `Finset` of lists of length `≤ L`!
  suffices hball : ∀ L : ℕ, {v : W | cs.length v ≤ L}.Finite from
    (hball (cs.length u)).subset hle
  intro L
  induction L with
  | zero =>
    apply (Set.finite_singleton (1 : W)).subset
    intro v hv
    exact cs.length_eq_zero_iff.mp (Nat.le_zero.mp hv)
  | succ L ih =>
    have hsub : {v : W | cs.length v ≤ L + 1} ⊆
        {v : W | cs.length v ≤ L} ∪
        (fun p : W × B => p.1 * cs.simple p.2) '' ({v : W | cs.length v ≤ L} ×ˢ Set.univ) := by
      intro v hv
      change cs.length v ≤ L + 1 at hv
      by_cases hL : cs.length v ≤ L
      · exact Or.inl hL
      · right
        have hv1 : v ≠ 1 := by intro h; subst h; simp at hL
        obtain ⟨b, hb⟩ := cs.exists_rightDescent_of_ne_one hv1
        have hlen := cs.isRightDescent_iff.mp hb
        refine ⟨(v * cs.simple b, b), ⟨by change cs.length (v * cs.simple b) ≤ L; omega, trivial⟩, ?_⟩
        simp [mul_assoc]
    exact (ih.union ((ih.prod Set.finite_univ).image _)).subset hsub

/-- Every finite parabolic subgroup `W_K` has a unique longest element `u_K ∈ W_K` characterized
by `∀ k ∈ K, cs.IsRightDescent u_K k`. -/
theorem existsUnique_parabolic_longest {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) (hfin : (parSub cs K : Set W).Finite) :
    ∃! u : W, u ∈ parSub cs K ∧ ∀ k ∈ K, cs.IsRightDescent u k := by
  classical
  let S := hfin.toFinset
  have hne : S.Nonempty := ⟨1, hfin.mem_toFinset.mpr (Subgroup.one_mem _)⟩
  obtain ⟨u, huS, humax⟩ := S.exists_max_image cs.length hne
  have humem : u ∈ parSub cs K := hfin.mem_toFinset.mp huS
  have hudesc : ∀ k ∈ K, cs.IsRightDescent u k := by
    intro k hk
    have huk : u * cs.simple k ∈ parSub cs K :=
      Subgroup.mul_mem _ humem (Subgroup.subset_closure ⟨k, hk, rfl⟩)
    have hle := humax (u * cs.simple k) (hfin.mem_toFinset.mpr huk)
    have hne_len := cs.length_mul_simple_ne u k
    exact lt_of_le_of_ne hle hne_len
  refine ⟨u, ⟨humem, hudesc⟩, ?_⟩
  rintro v ⟨hvmem, hvdesc⟩
  have h1 := length_mul_sub_of_all_rightDescent cs K hudesc (Subgroup.inv_mem _ hvmem)
  have h2 := length_mul_sub_of_all_rightDescent cs K hvdesc (Subgroup.inv_mem _ humem)
  have hinv_len : cs.length (u * v⁻¹) = cs.length (v * u⁻¹) := by
    rw [← cs.length_inv (u * v⁻¹), mul_inv_rev, inv_inv]
  rw [cs.length_inv] at h1 h2
  have h0 : cs.length (u * v⁻¹) = 0 := by omega
  exact (eq_of_mul_inv_eq_one (cs.length_eq_zero_iff.mp h0)).symm

/-- **Parabolic Bijection for Even-Crossing Steinberg**:
For every finite parabolic `W_K` with longest element `u_K`, `(w, v) ↦ w * u_K⁻¹ * v` is a bijection
`{w : W // ∀ k ∈ K, cs.IsRightDescent w k} × {v : W // v ∈ W_K} ≃ W` satisfying
`mI w + mI v = mI u_K + mI (w * u_K⁻¹ * v)`! -/
theorem parabolic_bijection {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (I : Finset B) (heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t))
    (K : Finset B) (hfin : (parSub cs K : Set W).Finite) :
    ∃ uK : W, uK ∈ parSub cs K ∧
      ∃ e : {w : W // ∀ k ∈ K, cs.IsRightDescent w k} × {v : W // v ∈ parSub cs K} ≃ W,
        ∀ w v, OMA.S_mo_275895.mI cs I w.1 + OMA.S_mo_275895.mI cs I v.1 =
          OMA.S_mo_275895.mI cs I uK + OMA.S_mo_275895.mI cs I (e (w, v)) := by
  classical
  obtain ⟨uK, ⟨huK_mem, huK_desc⟩, huK_uniq⟩ := existsUnique_parabolic_longest cs K hfin
  -- Helper: `∀ k ∈ K, IsRightDescent w k` iff `w = x * uK` for the unique minimal rep `x` of `w · W_K`!
  have hmin_rep : ∀ y : W, ∃ x : W, x⁻¹ * y ∈ parSub cs K ∧ (∀ b ∈ K, ¬ cs.IsRightDescent x b) :=
    fun y => (existsUnique_minimal_coset_rep cs K y).exists
  let minRep (y : W) : W := Classical.choose (hmin_rep y)
  have hminRep_mem (y : W) : (minRep y)⁻¹ * y ∈ parSub cs K :=
    (Classical.choose_spec (hmin_rep y)).1
  have hminRep_nd (y : W) : ∀ b ∈ K, ¬ cs.IsRightDescent (minRep y) b :=
    (Classical.choose_spec (hmin_rep y)).2
  have hminRep_uniq (y x : W) (hmem : x⁻¹ * y ∈ parSub cs K)
      (hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b) : x = minRep y := by
    obtain ⟨u, _, huniq⟩ := existsUnique_minimal_coset_rep cs K y
    exact (huniq x ⟨hmem, hnd⟩).trans (huniq (minRep y) ⟨hminRep_mem y, hminRep_nd y⟩).symm
  have h_desc_eq : ∀ w : W, (∀ k ∈ K, cs.IsRightDescent w k) → w = minRep w * uK := by
    intro w hw
    set x := minRep w
    set z := x⁻¹ * w
    have hz_mem : z ∈ parSub cs K := hminRep_mem w
    have hw_eq : w = x * z := by simp [z]
    have hz_desc : ∀ k ∈ K, cs.IsRightDescent z k := by
      intro k hk
      have hwk := hw k hk
      unfold IsRightDescent at hwk ⊢
      have hzk_mem : z * cs.simple k ∈ parSub cs K :=
        Subgroup.mul_mem _ hz_mem (Subgroup.subset_closure ⟨k, hk, rfl⟩)
      rw [hw_eq, mul_assoc, length_mul_of_not_rightDescent cs K (hminRep_nd w) hzk_mem,
        length_mul_of_not_rightDescent cs K (hminRep_nd w) hz_mem] at hwk
      omega
    have hzu : z = uK := huK_uniq z ⟨hz_mem, hz_desc⟩
    rw [hw_eq, hzu]
  have h_mul_uK_desc : ∀ y : W, ∀ k ∈ K, cs.IsRightDescent (minRep y * uK) k := by
    intro y k hk
    unfold IsRightDescent
    have huk_mem : uK * cs.simple k ∈ parSub cs K :=
      Subgroup.mul_mem _ huK_mem (Subgroup.subset_closure ⟨k, hk, rfl⟩)
    rw [mul_assoc, length_mul_of_not_rightDescent cs K (hminRep_nd y) huk_mem,
      length_mul_of_not_rightDescent cs K (hminRep_nd y) huK_mem]
    have := huK_desc k hk
    unfold IsRightDescent at this
    omega
  refine ⟨uK, huK_mem, ?_⟩
  let e : {w : W // ∀ k ∈ K, cs.IsRightDescent w k} × {v : W // v ∈ parSub cs K} ≃ W :=
    { toFun := fun p => p.1.1 * uK⁻¹ * p.2.1
      invFun := fun y => (⟨minRep y * uK, h_mul_uK_desc y⟩, ⟨(minRep y)⁻¹ * y, hminRep_mem y⟩)
      left_inv := by
        rintro ⟨⟨w, hw⟩, ⟨v, hv⟩⟩
        have hwx : w = minRep w * uK := h_desc_eq w hw
        have hy : w * uK⁻¹ * v = minRep w * v := by
          conv_lhs => rw [hwx]
          group
        have hmr : minRep w = minRep (w * uK⁻¹ * v) := by
          apply hminRep_uniq _ _ _ (hminRep_nd w)
          rw [hy]; simpa [mul_assoc] using hv
        ext
        · change minRep (w * uK⁻¹ * v) * uK = w
          rw [← hmr, ← hwx]
        · change (minRep (w * uK⁻¹ * v))⁻¹ * (w * uK⁻¹ * v) = v
          rw [← hmr, hy]; group
      right_inv := by
        intro y
        change (minRep y * uK) * uK⁻¹ * ((minRep y)⁻¹ * y) = y
        group }
  refine ⟨e, fun ⟨w, hw⟩ ⟨v, hv⟩ => ?_⟩
  have hwx : w = minRep w * uK := h_desc_eq w hw
  have he_eq : e (⟨w, hw⟩, ⟨v, hv⟩) = minRep w * v := by
    change w * uK⁻¹ * v = minRep w * v
    conv_lhs => rw [hwx]
    group
  have hm1 : OMA.S_mo_275895.mI cs I w =
      OMA.S_mo_275895.mI cs I (minRep w) + OMA.S_mo_275895.mI cs I uK := by
    conv_lhs => rw [hwx]
    exact mI_mul_of_length_add cs I heven
      (length_mul_of_not_rightDescent cs K (hminRep_nd w) huK_mem)
  have hm2 : OMA.S_mo_275895.mI cs I (e (⟨w, hw⟩, ⟨v, hv⟩)) =
      OMA.S_mo_275895.mI cs I (minRep w) + OMA.S_mo_275895.mI cs I v := by
    rw [he_eq]
    exact mI_mul_of_length_add cs I heven
      (length_mul_of_not_rightDescent cs K (hminRep_nd w) hv)
  dsimp only
  omega

end TitsRep

end TitsExchange


namespace OMA.R_mo_275895_R1

open OMA.S_mo_275895

private theorem even_crossing_rational {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (I : Finset B)
    (hJ : ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite)
    (heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t)) :
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI cs I = (p : PowerSeries ℚ) := by
  classical
  let D : W → Finset B := fun w => Finset.univ.filter (fun b => cs.IsRightDescent w b)
  have hD_one : ∃ e : W, mI cs I e = 0 ∧ ∀ w : W, D w = ∅ ↔ w = e := by
    refine ⟨1, ProdAndFibers.cost_one cs I, fun w => ?_⟩
    constructor
    · intro h
      by_contra hw
      obtain ⟨b, hb⟩ := cs.exists_rightDescent_of_ne_one hw
      have : b ∈ D w := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      rw [h] at this; exact Finset.notMem_empty b this
    · rintro rfl
      ext b
      simp [D, cs.not_isRightDescent_one]
  let Sfin : Finset (Finset B) :=
    Finset.univ.filter (fun K : Finset B => (TitsExchange.parSub cs K : Set W).Finite)
  have hS_cover : ∀ w : W, D w ∈ Sfin := by
    intro w
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact TitsExchange.parSub_finite_of_rightDescent cs (D w)
      (fun k hk => (Finset.mem_filter.mp hk).2)
  have hS_down : ∀ K ∈ Sfin, ∀ K' ⊆ K, K' ∈ Sfin := by
    intro K hK K' hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hKfin : (TitsExchange.parSub cs K : Set W).Finite := (Finset.mem_filter.mp hK).2
    refine hKfin.subset (Subgroup.closure_mono ?_)
    exact Set.image_mono (Finset.coe_subset.mpr hsub)
  let WK : Finset B → Finset W := fun K =>
    if h : (TitsExchange.parSub cs K : Set W).Finite then h.toFinset else ∅
  have hWK_mem : ∀ K ∈ Sfin, ∀ v : W, v ∈ WK K ↔ v ∈ TitsExchange.parSub cs K := by
    intro K hK v
    have hKfin : (TitsExchange.parSub cs K : Set W).Finite := (Finset.mem_filter.mp hK).2
    simp [WK, hKfin]
  have hWK_nonempty : ∀ K ∈ Sfin, ∃ u ∈ WK K, mI cs I u = 0 := by
    intro K hK
    exact ⟨1, (hWK_mem K hK 1).mpr (Subgroup.one_mem _), ProdAndFibers.cost_one cs I⟩
  let uK (K : Finset B) : W :=
    if h : K ∈ Sfin then
      Classical.choose (TitsExchange.parabolic_bijection cs I heven K (Finset.mem_filter.mp h).2)
    else 1
  let w0 (K : Finset B) : ℕ := mI cs I (uK K)
  refine SteinbergAlg.steinberg_rational_of_bijection (mI cs I)
    (ProdAndFibers.mI_fibers_finite cs I hJ) D hD_one Sfin hS_cover hS_down WK w0 hWK_nonempty ?_
  intro K hK
  have hKfin : (TitsExchange.parSub cs K : Set W).Finite := (Finset.mem_filter.mp hK).2
  have hspec := Classical.choose_spec (TitsExchange.parabolic_bijection cs I heven K hKfin)
  obtain ⟨_, e0, he0⟩ := hspec
  have huK_eq : uK K = Classical.choose (TitsExchange.parabolic_bijection cs I heven K hKfin) :=
    dif_pos hK
  let e1 : {w : W // K ⊆ D w} ≃ {w : W // ∀ k ∈ K, cs.IsRightDescent w k} :=
    Equiv.subtypeEquivRight fun w => by
      simp only [D, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  let e2 : {v : W // v ∈ WK K} ≃ {v : W // v ∈ TitsExchange.parSub cs K} :=
    Equiv.subtypeEquivRight (hWK_mem K hK)
  refine ⟨(Equiv.prodCongr e1 e2).trans e0, fun w v => ?_⟩
  change mI cs I w.1 + mI cs I v.1 = mI cs I (uK K) + mI cs I (e0 (e1 w, e2 v))
  rw [huK_eq]
  exact he0 (e1 w) (e2 v)

/-- H1: Rationality of `PI cs I` for connected infinite Coxeter systems with an odd finite
crossing bond between `I` and `S \ I`, when all distinct pairs in `I` have infinite Coxeter
order (`M s t = 0`, in particular when `|I| = 1`). -/
def H1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (I : Finset B),
    ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite →
    Infinite W →
    (∀ P : B → Prop, (∃ i, P i) → (∃ j, ¬ P j) → ∃ i j, P i ∧ ¬ P j ∧ M i j ≠ 2) →
    (∃ s ∈ I, ∃ t ∉ I, Odd (M s t)) →
    (∀ s ∈ I, ∀ t ∈ I, s ≠ t → M s t = 0) →
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI cs I = (p : PowerSeries ℚ)

/-- H2: Rationality of `PI cs I` for connected infinite Coxeter systems with an odd finite
crossing bond between `I` and `S \ I`, when some distinct pair in `I` has finite Coxeter
order (`M s t ≠ 0`). -/
def H2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (I : Finset B),
    ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite →
    Infinite W →
    (∀ P : B → Prop, (∃ i, P i) → (∃ j, ¬ P j) → ∃ i j, P i ∧ ¬ P j ∧ M i j ≠ 2) →
    (∃ s ∈ I, ∃ t ∉ I, Odd (M s t)) →
    (∃ s ∈ I, ∃ t ∈ I, s ≠ t ∧ M s t ≠ 0) →
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI cs I = (p : PowerSeries ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_275895.main := by
  intro h1 h2
  refine ProdAndFibers.direct_product_split ?_
  intro B W _ _ _ M cs I hJ hconn
  by_cases hfin : Finite W
  · exact ProdAndFibers.finite_W_rational cs I
  · have hinf : Infinite W := not_finite_iff_infinite.mp hfin
    by_cases heven : ∀ s ∈ I, ∀ t ∉ I, Even (M s t)
    · exact even_crossing_rational cs I hJ heven
    · push Not at heven
      obtain ⟨s, hs, t, ht, hneven⟩ := heven
      have hodd : ∃ s ∈ I, ∃ t ∉ I, Odd (M s t) := ⟨s, hs, t, ht, Nat.not_even_iff_odd.mp hneven⟩
      by_cases hIinf : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → M a b = 0
      · exact h1 B W M cs I hJ hinf hconn hodd hIinf
      · push Not at hIinf
        obtain ⟨a, ha, b, hb, hab, hMab⟩ := hIinf
        exact h2 B W M cs I hJ hinf hconn hodd ⟨a, ha, b, hb, hab, hMab⟩

theorem exact_equivalence : (H1 ∧ H2) ↔ type_of% @OMA.S_mo_275895.main := by
  refine ⟨fun ⟨h1, h2⟩ => main h1 h2, fun hm => ⟨?_, ?_⟩⟩
  · intro B W _ _ _ M cs I hJ _ _ _ _
    exact hm B W M cs I hJ
  · intro B W _ _ _ M cs I hJ _ _ _ _
    exact hm B W M cs I hJ

end OMA.R_mo_275895_R1
