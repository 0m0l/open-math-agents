import OMAStatements.S_mo_122416
import Mathlib

/-!
# Local bounds for signed sums of clique counts

MO 122416 (David Wood's answer, after Zykov) was first proved here by
@dogaozden in PR #75550. Instead of removing a maximum clique we use
vertex mass transfers. This adapts the signed clique density argument of
Bollobás and Schelp–Thomason (Zhao, Graph Theory and Additive Combinatorics,
§5.4) to local coefficient bounds, in the spirit of Kirsch–Nir and
Aragão–Souza (arXiv:2301.05678 and 2301.13189). The objective may mix ranks
and signs. A bound on each clique can use its own symmetric majorant.
-/
namespace OMA.CliqueMass
open Finset SimpleGraph Function
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def score (K : Finset ℕ) (A : Finset V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ k ∈ K, ∑ S ∈ powersetCard k (univ : Finset V), A S * ∏ v ∈ S, x v

def active (x : V → ℝ) := univ.filter fun v => x v ≠ 0

def move (x : V → ℝ) (i j : V) (t : ℝ) := update (update x i (x i + t)) j (x j - t)

def Quad (L : Prop) (f : ℝ → ℝ) :=
  ∃ a b : ℝ, (L → a = 0) ∧ ∀ t, f t = f 0 + t*(b - a*t)

lemma quad_sum {L : Prop} {ι : Type} {S : Finset ι} {f : ℝ → ι → ℝ}
    (h : ∀ v ∈ S, Quad L (fun t => f t v)) : Quad L (fun t => ∑ v ∈ S, f t v) := by
  unfold Quad at h
  choose! a b hab using h
  refine ⟨∑ v ∈ S, a v,∑ v ∈ S, b v,fun hL => sum_eq_zero fun v hv => (hab v hv).1 hL,?_⟩
  intro t
  rw [sum_mul,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun v hv => (hab v hv).2 t

lemma quad_move (K : Finset ℕ) (A : Finset V → ℝ) (x : V → ℝ) {i j : V} (h : i ≠ j) :
    Quad (∀ S, i ∈ S → j ∈ S → A S = 0) (fun t => score K A (move x i j t)) := by
  unfold score
  refine quad_sum fun k _ => quad_sum fun S _ => ?_
  unfold move
  by_cases hj : j ∈ S
  · simp_rw [prod_update_of_mem hj]
    by_cases hi : i ∈ S
    · simp_rw [prod_update_of_mem (show i ∈ S \ {j} by simp [h,hi])]
      let c := A S * ∏ v ∈ (S \ {j}) \ {i}, x v
      refine ⟨c,c*(x j-x i),fun hz => by simp [c,hz _ hi hj],?_⟩
      intro t
      unfold c
      ring
    · simp_rw [prod_update_of_notMem (show i ∉ S \ {j} by simp [hi])]
      exact ⟨0,-A S * ∏ v ∈ S \ {j}, x v,fun _ => rfl,fun t => by ring⟩
  · simp_rw [prod_update_of_notMem hj]
    by_cases hi : i ∈ S
    · simp_rw [prod_update_of_mem hi]
      exact ⟨0,A S * ∏ v ∈ S \ {i}, x v,fun _ => rfl,fun t => by ring⟩
    · simp_rw [prod_update_of_notMem hi]
      exact ⟨0,0,fun _ => rfl,fun t => by ring⟩

lemma strict_quad {L : Prop} {f : ℝ → ℝ} {x y : ℝ} (hq : Quad L f)
    (hx : 0 < x) (hy : 0 < y) (hl : f (-x) < f 0) (hr : f y < f 0)
    (hm : f ((y-x)/2) ≤ f 0) : ¬ L ∧ (f (y-x) = f 0 → x=y) := by
  obtain ⟨a,b,ha,h⟩ := hq
  rw [h (-x)] at hl
  rw [h y] at hr
  have h₁ : 0 < b+a*x := by nlinarith
  have h₂ : b-a*y < 0 := by nlinarith
  have h₃ : 0 < a := pos_of_mul_pos_left (by nlinarith : 0 < a*(x+y)) (by positivity)
  refine ⟨fun hL => h₃.ne' (ha hL),?_⟩
  rw [h ((y-x)/2)] at hm
  intro e
  rw [h (y-x)] at e
  by_contra ne
  nlinarith only [e,hm,mul_pos h₃ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]

def region (x : V → ℝ) : Set (V → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = ∑ i, x i ∧ ∀ i, x i = 0 → z i = 0}

omit [DecidableEq V] in
lemma compact (x : V → ℝ) : IsCompact (region x) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => ∑ i, x i))
  · simp only [region,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const))
  · intro z hz
    exact ⟨hz.1,fun i => (single_le_sum (f := z) (fun j _ => hz.1 j) (mem_univ i)).trans_eq hz.2.1⟩

lemma peak (K : Finset ℕ) (A : Finset V → ℝ) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ y ∈ region x, score K A x ≤ score K A y ∧
      ∀ i ∈ active y, ∀ j ∈ active y, i ≠ j →
        (¬ ∀ S, i ∈ S → j ∈ S → A S = 0) ∧
        (score K A (y ∘ Equiv.swap i j) = score K A y → y i = y j) := by
  let P := score K A
  have hc : Continuous P := by unfold P score; fun_prop
  have h₀ : x ∈ region x := ⟨hx,rfl,fun _ h => h⟩
  obtain ⟨z,hz,m⟩ := (compact x).exists_isMaxOn ⟨x,h₀⟩ hc.continuousOn
  obtain ⟨y,⟨hy,ey⟩,minimal⟩ := (measure fun u : V → ℝ => (active u).card).wf.has_min
    {u | u ∈ region x ∧ P u = P z} ⟨z,hz,rfl⟩
  refine ⟨y,hy,(m h₀).trans_eq ey.symm,?_⟩
  intro i hi j hj h
  have pi := lt_of_le_of_ne (hy.1 i) (mem_filter.mp hi).2.symm
  have pj := lt_of_le_of_ne (hy.1 j) (mem_filter.mp hj).2.symm
  let F := move y i j
  have valid (t : ℝ) (l : -y i ≤ t) (r : t ≤ y j) : F t ∈ region x ∧ active (F t) ⊆ active y := by
    have e (v : V) (hv : y v = 0) : F t v = 0 := by
      have hi' : v ≠ i := by rintro rfl; linarith
      have hj' : v ≠ j := by rintro rfl; linarith
      simp [F,move,hi',hj',hv]
    refine ⟨⟨?_,?_,fun v hv => e v (hy.2.2 v hv)⟩,fun v hv =>
      mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hv).2 (e v h)⟩⟩
    · intro v
      simp only [F,move,update_apply]
      split_ifs <;> linarith [hy.1 v]
    · have eq : F t = fun v => y v + (if i=v then t else 0) - (if j=v then t else 0) := by
        funext v
        simp only [F,move,update_apply]
        split_ifs <;> grind
      simp [eq,sum_add_distrib,sum_sub_distrib,hy.2.1]
  have edge (t : ℝ) (l : -y i ≤ t) (r : t ≤ y j) {v : V} (hv : v ∈ active y)
      (hzero : F t v = 0) : P (F t) < P y := by
    obtain ⟨ht,hs⟩ := valid t l r
    refine lt_of_le_of_ne ((m ht).trans_eq ey.symm) (fun e => minimal (F t) ⟨ht,e.trans ey⟩ ?_)
    exact card_lt_card ⟨hs,fun h' => (mem_filter.mp (h' hv)).2 hzero⟩
  have zero : F 0 = y := by simp [F,move]
  have swap : F (y j-y i) = y ∘ Equiv.swap i j := by
    funext v
    by_cases hi' : v=i
    · simp [hi',F,move,h]
    by_cases hj' : v=j
    · simp [hj',F,move]
    simp [hi',hj',F,move,Equiv.swap_apply_of_ne_of_ne]
  have H := strict_quad (quad_move K A y h) pi pj
  simp only [← show F = move y i j from rfl,zero,swap] at H
  exact H (edge _ le_rfl (by linarith) hi (by simp [F,move,h]))
    (edge _ (by linarith) le_rfl hj (by simp [F,move]))
    ((m (valid _ (by linarith) (by linarith)).1).trans_eq ey.symm)

omit [DecidableEq V] in
lemma symmetric (K : Finset ℕ) (b : ℕ → ℝ) (y : V → ℝ) (σ : Equiv.Perm V) :
    score K (fun S => b S.card) (y ∘ σ) = score K (fun S => b S.card) y := by
  refine sum_congr rfl fun k _ => ?_
  have h := powersetCard_map σ.toEmbedding k univ
  rw [map_univ_equiv] at h
  conv_rhs => rw [h,sum_map]
  simp [prod_map]

omit [DecidableEq V] in
lemma restrict (K : Finset ℕ) (A : Finset V → ℝ) (y : V → ℝ) :
    score K A y = ∑ k ∈ K, ∑ S ∈ powersetCard k (active y), A S * ∏ v ∈ S, y v := by
  refine sum_congr rfl fun k _ => Eq.symm (sum_subset ?_ ?_)
  · exact fun S hs => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩
  intro S hs he
  have h : ¬ S ⊆ active y := fun e => he (mem_powersetCard.mpr ⟨e,(mem_powersetCard.mp hs).2⟩)
  obtain ⟨v,hv,hn⟩ := not_subset.mp h
  simp [active] at hn
  rw [prod_eq_zero hv hn,mul_zero]

/-- Signed local inequality. Each clique T may use its own sequence b of real
coefficients to majorize the input coefficients on all its subcliques.
It suffices to check the claimed bound on the uniform mass vectors on 1 to
|T| points, using this one sequence. -/
theorem local_bound (G : SimpleGraph V) (K : Finset ℕ) (A : Finset V → ℝ)
    (hA : ∀ S, A S ≠ 0 → G.IsClique (S : Set V))
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) {W R : ℝ} (hw : (∑ v, x v) = W) (hp : 0 < W)
    (hB : ∀ T : Finset V, G.IsClique (T : Set V) → ∃ b : ℕ → ℝ,
      (∀ k ∈ K, ∀ S ∈ powersetCard k T, A S ≤ b k) ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ T.card →
        (∑ k ∈ K, (q.choose k : ℝ) * (b k * (W/q)^k)) ≤ R) :
    score K A x ≤ R := by
  obtain ⟨y,hy,le₁,h₁⟩ := peak K A hx
  have hT : G.IsClique (active y : Set V) := by
    intro i hi j hj h
    by_contra he
    apply (h₁ i hi j hj h).1
    exact fun S hsi hsj => by_contradiction fun hz => he (hA _ hz hsi hsj h)
  obtain ⟨b,hb,test⟩ := hB _ hT
  let B := fun S : Finset V => b S.card
  have le₂ : score K A y ≤ score K B y := by
    rw [restrict,restrict]
    refine sum_le_sum fun k hk => sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun v _ => hy.1 v)
    simpa [B,(mem_powersetCard.mp hS).2] using hb k hk S hS
  obtain ⟨z,hz,le₃,h₃⟩ := peak K B hy.1
  have sub : active z ⊆ active y := fun v h =>
    mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp h).2 (hz.2.2 v e)⟩
  have sum : (∑ v ∈ active z, z v) = W := by
    rw [show (∑ v ∈ active z, z v) = ∑ v, z v from sum_subset (subset_univ _)
      (by intro v _ h; simpa [active] using h),hz.2.1,hy.2.1,hw]
  have ne : (active z).Nonempty := nonempty_of_ne_empty (by
    intro h
    rw [h,sum_empty] at sum
    exact hp.ne sum)
  have hpos := card_pos.mpr ne
  obtain ⟨i,hi⟩ := ne
  have flat (v) (hv : v ∈ active z) : z v = z i := by
    by_cases h : v=i
    · exact congrArg z h
    exact (h₃ v hv i hi h).2 (symmetric K b z _)
  have c : z i = W / (active z).card := by
    rw [eq_div_iff (by exact_mod_cast hpos.ne')]
    rw [sum_eq_card_nsmul flat, nsmul_eq_mul,mul_comm] at sum
    exact sum
  refine le₁.trans (le₂.trans (le₃.trans (le_trans (le_of_eq ?_)
    (test _ hpos (card_le_card sub)))))
  rw [restrict]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl (g := fun _ => b k * (W/(active z).card)^k) ?_,
    sum_const,card_powersetCard,nsmul_eq_mul]
  intro S hS
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  rw [prod_eq_pow_card (fun v hv => flat v (hsub hv)),c]
  simp [B,hcard]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A version indexed explicitly by cliques, with arbitrary signed coefficients. -/
theorem clique_bound (K : Finset ℕ) (A : Finset V → ℝ)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) {W R : ℝ} (hw : (∑ v, x v) = W) (hp : 0 < W)
    (hB : ∀ T : Finset V, G.IsClique (T : Set V) → ∃ b : ℕ → ℝ,
      (∀ k ∈ K, ∀ S ∈ powersetCard k T, A S ≤ b k) ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ T.card →
        (∑ k ∈ K, (q.choose k : ℝ) * (b k * (W/q)^k)) ≤ R) :
    (∑ k ∈ K, ∑ S ∈ G.cliqueFinset k, A S * ∏ v ∈ S, x v) ≤ R := by
  classical
  let F (S : Finset V) := if G.IsClique S then A S else 0
  have hF : ∀ S, F S ≠ 0 → G.IsClique (S : Set V) := by
    intro S h
    exact of_not_not fun hn => h (if_neg hn)
  refine le_trans (le_of_eq ?_) (local_bound G K F hF x hx hw hp ?_)
  · apply sum_congr rfl
    intro k _
    have eq : G.cliqueFinset k =
        (powersetCard k univ).filter (fun S : Finset V => G.IsClique (S : Set V)) := by
      ext S
      simp [isNClique_iff,and_comm]
    rw [eq,sum_filter]
    simp [F,ite_mul]
  · intro T hT
    obtain ⟨b,hb,ht⟩ := hB T hT
    refine ⟨b,?_,ht⟩
    intro k hk S hS
    exact (if_pos (hT.subset (coe_subset.mpr (mem_powersetCard.mp hS).1))).le.trans (hb k hk S hS)

lemma step (k q : ℕ) (hq : 0 < q) (W : ℝ) :
    (q.choose (k+1) : ℝ) * (((k:ℝ)+1) * (W/q)^(k+1)) =
      q.choose k * (W * (1-(k:ℝ)/q) * (W/q)^k) := by
  by_cases h : k ≤ q
  · have e := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq q k)
    push_cast [Nat.cast_sub h] at e
    rw [← mul_assoc, e, pow_succ]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : q < k),
      Nat.choose_eq_zero_of_lt (by omega : q < k+1)]

/-- Charge a clique of size k using any upper bound on the order of a clique
containing it. The assignment can vary from one clique to the next. -/
theorem adjacent (k : ℕ) (r : Finset V → ℕ)
    (hr : ∀ T : Finset V, G.IsClique T → ∀ S ∈ powersetCard k T, T.card ≤ r S)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) {W : ℝ} (hw : (∑ v, x v) = W) (hp : 0 < W) :
    ((k:ℝ)+1) * (∑ S ∈ G.cliqueFinset (k+1), ∏ v ∈ S, x v) ≤
      ∑ S ∈ G.cliqueFinset k, W * (1-(k:ℝ)/r S) * ∏ v ∈ S, x v := by
  let B (s j : ℕ) := if j=k then -(W * (1-(k:ℝ)/s)) else (k:ℝ)+1
  have mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : B b k ≤ B a k := by
    simp only [B,if_true,neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast hab)) _
  have hB : ∀ T : Finset V, G.IsClique T → ∃ b : ℕ → ℝ,
      (∀ j ∈ ({k,k+1} : Finset ℕ), ∀ S ∈ powersetCard j T, B (r S) S.card ≤ b j) ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ T.card →
        (∑ j ∈ ({k,k+1} : Finset ℕ), (q.choose j : ℝ) * (b j * (W/q)^j)) ≤ 0 := by
    intro T hT
    refine ⟨B T.card,?_,?_⟩
    · intro j hj S hs
      rw [(mem_powersetCard.mp hs).2]
      simp at hj
      rcases hj with rfl|rfl
      · by_cases ht : 1 ≤ T.card
        · exact mono ht (hr T hT S hs)
        have h := card_le_card (mem_powersetCard.mp hs).1
        have := (mem_powersetCard.mp hs).2
        simp [B,show j = 0 by omega]
      · simp [B]
    · intro q hq hqT
      calc
        _ ≤ ∑ j ∈ ({k,k+1} : Finset ℕ), (q.choose j : ℝ) * (B q j * (W/q)^j) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          simp at hj
          rcases hj with rfl|rfl
          · exact mono hq hqT
          · simp [B]
        _ ≤ 0 := by
          rw [sum_pair (by omega : k ≠ k+1)]
          simp only [B,if_true,Nat.succ_ne_self,if_false]
          rw [step k q hq W]
          simp
  have h := clique_bound G {k,k+1} (fun S => B (r S) S.card) x hx hw hp hB
  rw [sum_pair (by omega : k ≠ k+1)] at h
  have e j : (∑ S ∈ G.cliqueFinset j, B (r S) S.card * ∏ v ∈ S, x v) =
      ∑ S ∈ G.cliqueFinset j, B (r S) j * ∏ v ∈ S, x v := by
    exact sum_congr rfl fun S hS => by rw [(mem_cliqueFinset_iff.mp hS).2]
  rw [e k,e (k+1)] at h
  simp [B,← mul_sum] at h
  linarith


/-- Zykov's bound for arbitrary clique size and nonnegative vertex weights. -/
theorem weighted {r : ℕ} (hr : 1 ≤ r) (h : G.CliqueFree (r+1)) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) {W : ℝ} (hw : (∑ v, x v) = W) (hp : 0 < W) (k : ℕ) :
    (∑ S ∈ G.cliqueFinset k, ∏ v ∈ S, x v) ≤ r.choose k * (W/r)^k := by
  induction k with
  | zero =>
    have e : G.cliqueFinset 0 = {∅} := by
      ext S
      simp [isNClique_iff]
      rintro rfl
      simp
    simp [e]
  | succ k ih =>
    by_cases hkr : r ≤ k
    · rw [(h.mono (Nat.succ_le_succ hkr)).cliqueFinset,sum_empty]
      positivity
    have rank (T : Finset V) (hT : G.IsClique T) : T.card ≤ r := by
      by_contra! he
      exact h.mono he T ⟨hT,rfl⟩
    have H := adjacent G k (fun _ => r) (fun T hT _ _ => rank T hT) x hx hw hp
    rw [← mul_sum] at H
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)+1 by positivity)
    have hn : 0 ≤ 1-(k:ℝ)/r := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by exact_mod_cast (le_of_not_ge hkr)))
    refine H.trans ((mul_le_mul_of_nonneg_left ih (mul_nonneg hp.le hn)).trans_eq ?_)
    linear_combination -(step k r hr W)

end
end OMA.CliqueMass

open OMA.CliqueMass SimpleGraph Finset in
theorem OMA.solution : type_of% @OMA.S_mo_122416.main := by
  classical
  intro n r hr G hG
  rcases Nat.eq_zero_or_pos n with hn|hn
  · have h : G.CliqueFree 3 := cliqueFree_of_card_lt (by simp [hn])
    simp [h.cliqueFinset,hn]
  simpa using weighted G hr hG (fun _ => 1) (by simp) (W := n) (by simp) (by positivity) 3
