import OMAReductions.R_Erdos911_erdos_911_R1
/-! Size Ramsey numbers at high average degree. Independent formalization using the
paper by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
https://hexagonmath.org/2611.00762v1 .

Proof map. G is the target, F a two-colour Ramsey host. We prove an eventual
lower bound M*q*e(G) on e(F) for every fixed natural M. The reductions to
degree bands and the transfer back to the real-valued question come first;
the final application is at the bottom of the file. We work with graphs
on the original vertex sets, allowing isolated vertices. In particular,
edge counts and active vertex counts are separate quantities.

The proof follows the structural strategy of the paper, not its precise
parameters. Among the changes here are finite counting in place of several
probability arguments, and the minimum-potential argument in the last
part, which makes the two final list-covering regimes uniform. -/
open SimpleGraph Finset Filter
namespace D911

variable {V W : Type} {n m : ℕ}

def Hosts (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∀ R : SimpleGraph W, R ≤ F → G.IsContained R ∨ G.IsContained (F \ R)

theorem clique_copy (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (hc : S.card = n)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → H.Adj a b) : G.IsContained H := by
  let e := (S.equivFinOfCardEq hc).symm
  have he : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  exact ⟨⟨⟨fun i => (e i).val, fun {a b} hab =>
    h _ (e a).property _ (e b).property (he.ne hab.ne)⟩,he⟩⟩

theorem has_host (G : SimpleGraph (Fin n)) :
    Hosts (⊤ : SimpleGraph (Fin (Nat.choose (n+n) n))) G := by
  classical
  intro R _
  let c (U : Finset (Fin (Nat.choose (n+n) n))) : Bool :=
    decide (∃ i ∈ U, ∃ j ∈ U, R.Adj i j)
  have hc (i j : Fin (Nat.choose (n+n) n)) : c {i,j} = true ↔ R.Adj i j := by
    simp [c,adj_comm (G := R) j i]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose n n c univ (by simp) with
    ⟨S,_,hs,hs'⟩|⟨S,_,hs,hs'⟩
  · right
    refine clique_copy _ _ S hs ?_
    intro i hi j hj h
    rw [sdiff_adj,top_adj]
    refine ⟨h,fun hh => ?_⟩
    have := hs' {i,j} (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) (by simp [h])
    simp [(hc i j).mpr hh] at this
  · left
    refine clique_copy _ _ S hs ?_
    intro i hi j hj h
    exact (hc i j).mp (hs' {i,j} (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) (by simp [h]))

theorem min_host (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.edgeSet.ncard = sizeRamsey G G ∧ Hosts F G := by
  let A : Set ℕ := {a | ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.edgeSet.ncard = a ∧ Hosts F G}
  have h : A.Nonempty := ⟨_,_,_,rfl,has_host G⟩
  exact Nat.sInf_mem h

theorem Hosts.mono {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} {F : SimpleGraph (Fin k)} (hf : Hosts F H) (h : G.IsContained H) : Hosts F G := by
  intro R hr
  exact (hf R hr).imp (fun h' => h.trans h') (fun h' => h.trans h')

open scoped Classical
noncomputable section
variable [Fintype V]
def active (H : SimpleGraph V) : Finset V := univ.filter (· ∈ H.support)
theorem mem_active {H : SimpleGraph V} {i : V} : i ∈ active H ↔ i ∈ H.support := by simp [active]
def cost (w : V → ℕ) (H : SimpleGraph V) := ∑ i ∈ active H, w i
/- A maximizer of edge gain minus vertex cost trims all low-degree vertices at once. -/
theorem peel (G : SimpleGraph V) (w : V → ℕ) (D : ℕ) :
    ∃ H ≤ G, D * G.edgeSet.ncard + cost w H ≤ D * H.edgeSet.ncard + cost w G ∧
      ∀ v ∈ H.support, w v ≤ D * (H.incidenceSet v).ncard := by
  let S := univ.filter (fun H => H ≤ G)
  have ex : S.Nonempty := ⟨G, by simp [S]⟩
  let f (H : SimpleGraph V) : ℤ := ↑(D * H.edgeSet.ncard) - ↑(cost w H)
  obtain ⟨H,hH,hm⟩ := Finset.exists_max_image S f ex
  have hle : H ≤ G := (mem_filter.mp hH).2
  refine ⟨H,hle,?_,?_⟩
  · have := hm G (by simp [S])
    unfold f at this
    omega
  · intro v hv
    let K := H.deleteIncidenceSet v
    have comp := hm K (mem_filter.mpr ⟨mem_univ _,(H.deleteIncidenceSet_le v).trans hle⟩)
    have edges : K.edgeSet.ncard + (H.incidenceSet v).ncard = H.edgeSet.ncard := by
      unfold K; rw [edgeSet_deleteIncidenceSet]
      exact Set.ncard_sdiff_add_ncard_of_subset (H.incidenceSet_subset v)
    have drop : cost w K + w v ≤ cost w H := by
      have sub : active K ⊆ (active H).erase v := by
        intro u hu
        obtain ⟨hu',hne⟩ := H.support_deleteIncidenceSet_subset v (mem_active.mp hu)
        exact mem_erase.mpr ⟨hne,mem_active.mpr hu'⟩
      have hh := Finset.sum_le_sum_of_subset sub (f := w)
      have hv' : v ∈ active H := mem_active.mpr hv
      exact (Nat.add_le_add_right hh _).trans_eq (Finset.sum_erase_add _ _ hv')
    have ew := congrArg (D * ·) edges
    rw [Nat.mul_add] at ew
    unfold f at comp
    omega

def Thick (d : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ v ∈ H.support, d ≤ (H.incidenceSet v).ncard

theorem peel_half (G : SimpleGraph (Fin n)) (d : ℕ) (he : 2 * d * n ≤ G.edgeSet.ncard) :
    ∃ H ≤ G, G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard ∧ Thick d H := by
  obtain ⟨H,hs,hk,hd⟩ := peel G (fun _ => d) 1
  refine ⟨H,hs,?_,fun v hv => by simpa using hd v hv⟩
  have hc : cost (fun _ => d) G ≤ n * d := by
    simp only [cost,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (active G))
  rw [show 2 * d * n = 2 * (n * d) by ring] at he
  omega

def LargeMinimum : Prop :=
  ∀ M : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n m : ℕ) (G : SimpleGraph (Fin n))
    (F : SimpleGraph (Fin m)), 0 < G.edgeSet.ncard → Thick d G → Hosts F G →
    M * d * G.edgeSet.ncard < F.edgeSet.ncard

theorem scale (a : ℕ → ℕ) :
    ∃ p : ℝ → ℕ, Tendsto (fun x => (p x : ℝ)) atTop atTop ∧
      ∀ᶠ x in (atTop : Filter ℝ), a (p x) ≤ ⌊x / 2⌋₊ := by
  let S (x : ℝ) := (range (⌊x / 2⌋₊ + 1)).filter (fun k => a k ≤ ⌊x / 2⌋₊)
  let p (x : ℝ) : ℕ := (S x).sup id
  have hm (k : ℕ) : ∀ᶠ x in (atTop : Filter ℝ), k ∈ S x := by
    filter_upwards [eventually_ge_atTop (2 * (k + (a k : ℝ)) : ℝ)] with x hx
    have hh : k + a k ≤ ⌊x / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  refine ⟨p,tendsto_atTop.2 ?_,?_⟩
  · intro b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [hm k] with x hx
    have hp : k ≤ p x := Finset.le_sup (f := id) hx
    exact hk.le.trans (Nat.cast_le.mpr hp)
  · filter_upwards [hm 0] with x hx
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (S x) ⟨_,hx⟩ id
    have hp : p x = i := he
    rw [hp]
    exact (mem_filter.mp hi).2

theorem finish (h : LargeMinimum) :
    ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
      ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * n ≤ (G.edgeSet.ncard : ℝ) →
          f C * G.edgeSet.ncard < (sizeRamsey G G : ℝ) := by
  choose a ha using h
  obtain ⟨p,hp,hx⟩ := scale (fun i => a (8*i))
  refine ⟨fun x => (p x : ℝ) * x,?_,?_⟩
  · apply hp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (mul_div_cancel_right₀ _ hx.ne').symm
  obtain ⟨C₀,hC₀⟩ := eventually_atTop.1 hx
  refine ⟨max C₀ 4,?_⟩
  intro C hC n G hn hG
  obtain ⟨hC',h4⟩ := max_le_iff.mp hC
  let d := ⌊C / 2⌋₊
  have hd : (d : ℝ) ≤ C / 2 := Nat.floor_le (by linarith)
  have hc : C ≤ 4 * (d : ℝ) := by
    have hh : C / 2 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have he : 2 * d * n ≤ G.edgeSet.ncard := by
    have hh : (2 : ℝ) * d * n ≤ G.edgeSet.ncard :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * (d : ℝ) ≤ C)
        (Nat.cast_nonneg n)).trans hG
    exact_mod_cast hh
  obtain ⟨H,hsub,heh,hth⟩ := peel_half G d he
  obtain ⟨m,F,hF,hhost⟩ := min_host G
  have hd' : 1 ≤ d := Nat.le_floor (by norm_num; linarith)
  have pos : 0 < 2 * d * n := by positivity
  have bound := ha (8 * p C) d (hC₀ C hC') n m H F (by omega) hth
    (hhost.mono (.of_le hsub))
  rw [hF] at bound
  calc
    _ ≤ (p C : ℝ) * (4 * d) * (2 * H.edgeSet.ncard) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
        (by exact_mod_cast heh) (Nat.cast_nonneg _) (by positivity)
    _ = ((8 * p C * d * H.edgeSet.ncard : ℕ) : ℝ) := by push_cast; ring
    _ < _ := Nat.cast_lt.mpr bound

def val (G : SimpleGraph V) (x : V) := (G.incidenceSet x).ncard

theorem val_mono {G H : SimpleGraph V} (h : H ≤ G) (v : V) : val H v ≤ val G v :=
  Set.ncard_le_ncard (fun _ hx => ⟨edgeSet_mono h hx.1,hx.2⟩ :
    H.incidenceSet v ⊆ G.incidenceSet v)

theorem val_le (G : SimpleGraph V) (v : V) : val G v ≤ G.edgeSet.ncard :=
  Set.ncard_le_ncard (G.incidenceSet_subset v)

theorem total (G : SimpleGraph V) : ∑ v, val G v = 2 * G.edgeSet.ncard := by
  have hh (v : V) : val G v = G.degree v :=
    (Set.fintypeCard_eq_ncard _).symm.trans (G.card_incidenceSet_eq_degree v)
  simp_rw [hh]
  rw [G.sum_degrees_eq_twice_card_edges,edgeFinset_card,Set.fintypeCard_eq_ncard]

theorem cut_sum {G H : SimpleGraph V} (h : H ≤ G) :
    (G \ H).edgeSet.ncard + H.edgeSet.ncard = G.edgeSet.ncard := by
  rw [edgeSet_sdiff]
  exact Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono h)

def tailG (G : SimpleGraph V) (q : ℕ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ q ≤ val G i ∧ q ≤ val G j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem tail_sub (G : SimpleGraph V) (q : ℕ) : tailG G q ≤ G := fun _ _ h => h.1
omit [Fintype V] in
theorem tail_down (G : SimpleGraph V) {q r : ℕ} (h : q ≤ r) :
    tailG G r ≤ tailG G q := fun _ _ e => ⟨e.1,h.trans e.2.1,h.trans e.2.2⟩

def band (G : SimpleGraph V) (q : ℕ) := tailG G q \ tailG G (2*q)

omit [Fintype V] in
theorem band_sub (G : SimpleGraph V) (q : ℕ) : band G q ≤ G :=
  sdiff_le.trans (tail_sub G q)

omit [Fintype V] in
theorem band_bound {G : SimpleGraph V} {q : ℕ} {u v : V} (h : (band G q).Adj u v) :
    q ≤ val G u ∧ q ≤ val G v ∧ (val G u < 2*q ∨ val G v < 2*q) := by
  obtain ⟨⟨he,h1,h2⟩,hh⟩ := (sdiff_adj _ _ _ _).mp h
  exact ⟨h1,h2,or_iff_not_imp_left.mpr (fun hm => lt_of_not_ge
    (fun hv => hh ⟨he,le_of_not_gt hm,hv⟩))⟩

def potential (G : SimpleGraph V) (q : ℕ) := ∑ v, (2 * val G v - q)

theorem potential_sum (G : SimpleGraph V) (q : ℕ) :
    cost (fun _ => q) (band G q) + potential G (2*q) ≤ potential G q := by
  simp only [cost, active, sum_filter, potential, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro v _
  split_ifs with h
  · obtain ⟨u,hu⟩ := (mem_support _).mp h
    have := (band_bound hu).1
    omega
  · omega

theorem potential_le (G : SimpleGraph V) (q : ℕ) :
    potential G q ≤ 4 * G.edgeSet.ncard := by
  apply le_trans (b := ∑ v, 2 * val G v)
  · exact sum_le_sum (fun _ _ => Nat.sub_le _ _)
  rw [← mul_sum,total]; omega

def lightSide (G : SimpleGraph V) (P : ℕ) :=
  ∀ ⦃i j⦄, G.Adj i j → val G i ≤ P ∨ val G j ≤ P

def Low (q : ℕ) (H : SimpleGraph V) : Prop :=
  (∀ v ∈ H.support, q ≤ 128 * val H v) ∧ (∀ v ∈ H.support, val H v ≤ q^210) ∧ lightSide H (2*q)

def High (q : ℕ) (H : SimpleGraph V) : Prop :=
  ∃ L : V → Prop, (∀ ⦃v u⦄, H.Adj v u → (L v ↔ ¬L u)) ∧
    (∀ v ∈ H.support, q ≤ 128 * val H v) ∧
    (∀ v ∈ H.support, L v → q^210 < 8 * val H v) ∧
    (∀ v ∈ H.support, ¬L v → val H v ≤ 2*q)

def light (B : SimpleGraph V) (q : ℕ) : SimpleGraph V where
  Adj i j := B.Adj i j ∧ val B i ≤ q^210 ∧ val B j ≤ q^210
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem light_sub (B : SimpleGraph V) (q : ℕ) : light B q ≤ B := fun _ _ h => h.1

theorem heavy_adj {G : SimpleGraph V} {q : ℕ} (hq : 2 ≤ q) {u v : V}
    (h : (band G q \ light (band G q) q).Adj u v) :
    (q^210 < val (band G q) u ↔ ¬ q^210 < val (band G q) v) ∧
    (¬ q^210 < val (band G q) u → val G u < 2*q) := by
  obtain ⟨he,h'⟩ := (sdiff_adj _ _ _ _).mp h
  have hp : 2*q ≤ q^210 := calc
    _ ≤ q^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hq
    _ ≤ q^210 := Nat.pow_le_pow_right (by omega) (by decide)
  have hc : ¬ (val (band G q) u ≤ q^210 ∧ val (band G q) v ≤ q^210) :=
    fun ht => h' ⟨he,ht⟩
  have := (band_bound he).2.2
  have hu := val_mono (band_sub G q) u
  have hv := val_mono (band_sub G q) v
  omega

theorem cost_mono {G H : SimpleGraph V} (h : H ≤ G) (w : V → ℕ) : cost w H ≤ cost w G :=
  sum_le_sum_of_subset (fun _ hx => mem_active.mpr (support_mono h (mem_active.mp hx)))

/- Split by degree in the band. The extra vertex cost is paid by the drop
in potential; this is what permits a dyadic summation with no logarithmic loss. -/
theorem split_band (G : SimpleGraph V) {q : ℕ} (hq : 2 ≤ q) :
    ∃ L ≤ G, ∃ U ≤ G, Low q L ∧ High q U ∧
      96 * (band G q).edgeSet.ncard + 2 * potential G (2*q) ≤
        128 * L.edgeSet.ncard + 128 * U.edgeSet.ncard + 2 * potential G q := by
  let B := band G q
  let C := light B q
  let D := B \ C
  have hc : C ≤ B := light_sub _ _
  have hd : D ≤ B := sdiff_le
  obtain ⟨L,hl,eL,mL⟩ := peel C (fun _ => q) 128
  obtain ⟨U,hu,eU,mU⟩ := peel D (fun v => q + 16 * val B v) 128
  refine ⟨L,hl.trans (hc.trans (band_sub _ _)), U,hu.trans (hd.trans (band_sub _ _)), ?_,?_,?_⟩
  · refine ⟨mL,?_,?_⟩
    · intro v hv
      obtain ⟨u,h⟩ := (mem_support _).mp hv
      exact (val_mono (hl.trans hc) v).trans (hl h).2.1
    intro i j e
    have hm := hl.trans (hc.trans (band_sub _ _))
    exact (band_bound (hc (hl e))).2.2.imp
      (fun h => (val_mono hm i).trans h.le) (fun h => (val_mono hm j).trans h.le)
  · refine ⟨fun v => q^210 < val B v, fun _ _ h => (heavy_adj hq (hu h)).1,?_,?_,?_⟩
    · exact fun v hv => (Nat.le_add_right _ _).trans (mU v hv)
    · intro v hv h
      have hh : q + 16 * val B v ≤ 128 * val U v := mU v hv
      omega
    · intro v hv h
      obtain ⟨u,he⟩ := (mem_support _).mp hv
      exact (val_mono (hu.trans (hd.trans (band_sub _ _))) v).trans
        ((heavy_adj hq (hu he)).2 h).le
  · have cL := cost_mono hc (fun _ => q)
    have cU : cost (fun v => q + 16 * val B v) D ≤
        cost (fun _ => q) B + 32 * B.edgeSet.ncard := by
      unfold cost
      rw [sum_add_distrib,← mul_sum]
      have hv := sum_le_sum_of_subset (subset_univ (active D)) (f := val B)
      rw [total] at hv
      have hsum : ∑ _v ∈ active D, q ≤ ∑ _v ∈ active B, q :=
        cost_mono hd (fun _ => q)
      refine Nat.add_le_add hsum ?_
      omega
    have hh : D.edgeSet.ncard + C.edgeSet.ncard = B.edgeSet.ncard := cut_sum hc
    have hp : cost (fun _ => q) B + potential G (2*q) ≤ potential G q := potential_sum G q
    change 96 * B.edgeSet.ncard + _ ≤ _
    omega

theorem dyadic (G : SimpleGraph V) (M E q : ℕ) (hq : 2 ≤ q)
    (h : ∀ r ≥ q, ∀ H ≤ G, Low r H ∨ High r H → M * r * H.edgeSet.ncard ≤ E) :
    96 * (M * q * (tailG G q).edgeSet.ncard) ≤
      512 * E + 2 * (M * q * potential G q) := by
  by_cases hq' : G.edgeSet.ncard < q
  · have hb : tailG G q = ⊥ := by
      apply le_bot_iff.mp
      intro i j e
      exact False.elim ((not_le.mpr hq') (e.2.1.trans (val_le G i)))
    simp [hb]
  have ih := dyadic G M E (2*q) (by omega) (fun r hr => h r (by omega))
  obtain ⟨L,hL,U,hU,l,u,e⟩ := split_band G hq
  have el := h q le_rfl L hL (Or.inl l)
  have eu := h q le_rfl U hU (Or.inr u)
  have ec : (band G q).edgeSet.ncard + (tailG G (2*q)).edgeSet.ncard =
      (tailG G q).edgeSet.ncard := cut_sum (tail_down G (by omega))
  have ee := congrArg (fun x => M * q * x) ec
  have em := Nat.mul_le_mul_left (M*q) e
  linarith only [ih,el,eu,ee,em]
termination_by G.edgeSet.ncard + 1 - q
decreasing_by omega

def BandBound (P : ∀ {V : Type}, ℕ → SimpleGraph V → Prop) : Prop :=
  ∀ M : ℕ, ∃ d : ℕ, ∀ q ≥ d, ∀ (n m : ℕ) (G : SimpleGraph (Fin n))
    (F : SimpleGraph (Fin m)), P q G → Hosts F G → M * q * G.edgeSet.ncard ≤ F.edgeSet.ncard

theorem large (lo : BandBound (@Low)) (hi : BandBound (@High)) : LargeMinimum := by
  intro M
  let k := 8 * (M + 1)
  obtain ⟨i,hl⟩ := lo k
  obtain ⟨j,hu⟩ := hi k
  refine ⟨max 2 (max i j),?_⟩
  intro d hd n m G F hg ht hf
  have h := dyadic G k F.edgeSet.ncard d (by omega) (by
    intro q hq H hs hp
    have hh := hf.mono (.of_le hs)
    exact hp.elim (fun h => hl q (by omega) n m H F h hh)
      (fun h => hu q (by omega) n m H F h hh))
  have he : tailG G d = G := by
    refine le_antisymm (tail_sub _ _) ?_
    intro u v e
    exact ⟨e, ht u ((mem_support G).mpr ⟨v,e⟩), ht v ((mem_support G).mpr ⟨u,e.symm⟩)⟩
  rw [he] at h
  have h' := Nat.mul_le_mul_left (k*d) (potential_le G d)
  have hd' : 0 < d := by omega
  have hp := Nat.mul_pos hd' hg
  have hnn := Nat.zero_le (M*d*G.edgeSet.ncard)
  unfold k at h h'
  linarith only [h,h',hp,hnn]

theorem val_eq (G : SimpleGraph V) (x : V) : val G x = G.degree x :=
  (Set.fintypeCard_eq_ncard _).symm.trans (G.card_incidenceSet_eq_degree x)

theorem val_pos {G : SimpleGraph V} {v u : V} (h : G.Adj v u) : 0 < val G v :=
  (Set.ncard_pos (Set.toFinite (G.incidenceSet v))).mpr ⟨_,G.mk'_mem_incidenceSet_left_iff.mpr h⟩

theorem cover_bound (G : SimpleGraph V) (S : Finset V)
    (h : ∀ ⦃u v⦄, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.edgeSet.ncard ≤ ∑ v ∈ S, val G v := by
  let B (v : V) := (G.incidenceSet v).toFinset
  have hh : G.edgeSet.toFinset ⊆ S.biUnion B := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ v u =>
      have ha : G.Adj v u := by simpa using he
      rcases h ha with hv|hu
      · exact mem_biUnion.mpr ⟨v,hv,Set.mem_toFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr ha)⟩
      · exact mem_biUnion.mpr ⟨u,hu,Set.mem_toFinset.mpr (G.mk'_mem_incidenceSet_right_iff.mpr ha)⟩
  have ht := (card_le_card hh).trans (Finset.card_biUnion_le)
  simpa only [B,Set.toFinset_card,Set.fintypeCard_eq_ncard,val] using ht

def interior (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ P i ∧ P j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem interior_le (G : SimpleGraph V) (P : V → Prop) : interior G P ≤ G :=
  fun _ _ h => h.1

theorem host_cover [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} (h : Hosts F G)
    (v : V) : ∃ S : Finset V, val G v * S.card ≤ 2 * F.edgeSet.ncard ∧
      ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∨ y ∈ S := by
  let P (u : W) := val F u < val G v
  let R := interior F P
  have hr : R ≤ F := interior_le _ _
  rcases h R hr with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · have hh : val G v ≤ val R (f v) := by rw [val_eq,val_eq]; exact f.degree_le v
    by_cases hz : 0 < val G v
    · obtain ⟨w,hw⟩ := (Set.ncard_pos (Set.toFinite (R.incidenceSet (f v)))).mp (hz.trans_le hh : 0 < (R.incidenceSet (f v)).ncard)
      induction w using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨he,hv⟩ := R.mk'_mem_incidenceSet_iff.mp hw
        have hP : P (f v) := hv.elim (fun h => h.symm ▸ he.2.1) (fun h => h.symm ▸ he.2.2)
        exact (not_le.mpr hP (hh.trans (val_mono hr _))).elim
    · exact ⟨univ,by simp [Nat.eq_zero_of_not_pos hz],by simp⟩
  let S := univ.filter (fun x => ¬P (f x))
  refine ⟨S,?_,?_⟩
  · calc
      _ = ∑ _x ∈ S, val G v := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ S, val F (f x) := sum_le_sum (fun x hx =>
        le_of_not_gt ((mem_filter.mp hx).2))
      _ = ∑ y ∈ S.image f, val F y := (sum_image (Function.Injective.injOn f.injective)).symm
      _ ≤ ∑ y, val F y := sum_le_sum_of_subset (subset_univ _)
      _ = _ := total _
  · intro x y he
    have hh := (sdiff_adj _ _ _ _).mp (f.toHom.map_adj he)
    by_cases hx : P (f x)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,fun hy => hh.2 ⟨hh.1,hx,hy⟩⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hx⟩)

theorem val_total_le (G : SimpleGraph V) (S : Finset V) :
    ∑ i ∈ S, val G i ≤ 2 * G.edgeSet.ncard :=
  (sum_le_sum_of_subset (subset_univ _)).trans_eq (total G)

theorem bip_cut (G : SimpleGraph V) {L : V → Prop} {S : Finset V} {q : ℕ}
    (bi : ∀ ⦃i j⦄, G.Adj i j → (L i ↔ ¬L j))
    (cap : ∀ i ∈ G.support, ¬L i → val G i ≤ 2*q)
    (hc : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∨ y ∈ S) :
    ∃ B ≤ G, G.edgeSet.ncard ≤ B.edgeSet.ncard + 2*q * S.card ∧
      ∀ i ∈ B.support, L i → i ∈ S := by
  let B := interior G (fun i => L i ∨ i ∉ S)
  have hb : B ≤ G := interior_le _ _
  refine ⟨B,hb,?_,?_⟩
  · let T := S.filter (fun i => ¬L i ∧ i ∈ G.support)
    have ht : (G \ B).edgeSet.ncard ≤ ∑ v ∈ T, val (G \ B) v := by
      apply cover_bound
      intro i j h
      obtain ⟨he,h'⟩ := (sdiff_adj _ _ _ _).mp h
      by_cases hi : L i ∨ i ∉ S
      · have hj : ¬ (L j ∨ j ∉ S) := fun hj => h' ⟨he,hi,hj⟩
        push Not at hj
        exact Or.inr (mem_filter.mpr ⟨hj.2,hj.1,(mem_support _).mpr ⟨i,he.symm⟩⟩)
      · push Not at hi
        exact Or.inl (mem_filter.mpr ⟨hi.2,hi.1,(mem_support _).mpr ⟨j,he⟩⟩)
    have hu : ∑ v ∈ T, val (G \ B) v ≤ 2*q * S.card := calc
      _ ≤ ∑ _v ∈ T, 2*q := by
        apply sum_le_sum
        intro v hv
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hv
        exact (val_mono sdiff_le v).trans (cap v h2 h1)
      _ = 2*q * T.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
    have := cut_sum hb
    omega
  · intro i hi h
    obtain ⟨j,he⟩ := (mem_support _).mp hi
    exact (hc he.1).resolve_right (he.2.2.resolve_left ((bi he.1).mp h))

theorem thick_cost {G : SimpleGraph V} {q : ℕ}
    (h : ∀ i ∈ G.support, q ≤ 128 * val G i) :
    cost (fun _ => q) G ≤ 256 * G.edgeSet.ncard := by
  calc
    _ ≤ ∑ i ∈ active G, 128 * val G i := sum_le_sum (fun _ hi => h _ (mem_active.mp hi))
    _ = 128 * ∑ i ∈ active G, val G i := (mul_sum _ _ _).symm
    _ ≤ _ := by have := val_total_le G (active G); omega

def RegularBand (q P : ℕ) (H : SimpleGraph V) : Prop :=
  q^209 ≤ P ∧ ∃ L : V → Prop, (∀ ⦃v u⦄, H.Adj v u → (L v ↔ ¬L u)) ∧
    (∀ v ∈ H.support, L v → P ≤ 2048 * q^2 * val H v ∧ val H v ≤ P) ∧
    (∀ v ∈ H.support, ¬L v → q ≤ 2048 * val H v ∧ val H v ≤ 2*q)

theorem cover_cost {G : SimpleGraph V} {q : ℕ}
    (h : ∀ i ∈ G.support, q ≤ 128 * val G i) {B : SimpleGraph V} (hb : B ≤ G)
    {L : V → Prop} {S : Finset V} (hc : ∀ i ∈ B.support, L i → i ∈ S) (P : ℕ) :
    cost (fun i => if L i then P else q^2*q) B ≤
      P * S.card + q^2 * (256 * G.edgeSet.ncard) := by
  let T := (active B).filter L
  have ht : T ⊆ S := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact hc i (mem_active.mp h₁) h₂
  have hh : ∑ i ∈ active B, (if L i then P else 0) ≤ P * S.card := by
    rw [← sum_filter]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left P (card_le_card ht)
  have hk : ∑ _i ∈ active B, q ≤ 256 * G.edgeSet.ncard :=
    (cost_mono hb _).trans (thick_cost h)
  calc
    _ ≤ ∑ i ∈ active B, ((if L i then P else 0) + q^2 * q) :=
      sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add hh (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hk)

theorem normalize [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} {q : ℕ}
    (hq : 8 ≤ q) (h : High q G) (hf : Hosts F G)
    (he : 0 < G.edgeSet.ncard) (hu : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard) :
    ∃ B ≤ G, ∃ P, RegularBand q P B ∧ G.edgeSet.ncard ≤ 2 * B.edgeSet.ncard := by
  obtain ⟨L,hbi,hl,hbig,hr⟩ := h
  have hL : ∃ v ∈ G.support, L v := by
    obtain ⟨e,he⟩ := (Set.ncard_pos (Set.toFinite G.edgeSet)).mp he
    induction e using Sym2.inductionOn with
    | _ v u =>
      have h : G.Adj v u := he
      by_cases hv : L v
      · exact ⟨v,(mem_support _).mpr ⟨u,h⟩,hv⟩
      · exact ⟨u,(mem_support _).mpr ⟨v,h.symm⟩,(hbi h.symm).mpr hv⟩
  obtain ⟨v,hv,hv'⟩ := hL
  obtain ⟨z,_,hz⟩ := exists_max_image univ (val G) ⟨v,mem_univ _⟩
  let P := val G z
  have hp : q^209 ≤ P := by
    have hh := hbig v hv hv'
    have h₀ : val G v ≤ P := hz v (mem_univ _)
    have h₁ := Nat.mul_le_mul_left (q^209) hq
    rw [show (210 : ℕ) = 209+1 from rfl, pow_succ] at hh
    omega
  obtain ⟨S,hs,hc⟩ := host_cover hf z
  have hs' : P * S.card ≤ 2 * (q^2 * G.edgeSet.ncard) :=
    hs.trans (Nat.mul_le_mul_left _ hu)
  obtain ⟨A,ha,hae,hat⟩ := bip_cut G hbi hr hc
  have ha' : 8 * (2 * q * S.card) ≤ G.edgeSet.ncard := by
    have hpp : 32 * q^3 ≤ P := calc
      _ ≤ q^2 * q^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = q^5 := (pow_add q 2 3).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 209)).trans hp
    have hhh := (Nat.mul_le_mul_right S.card hpp).trans hs'
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 * q^2)
    linarith only [hhh]
  let w (i : V) := if L i then P else q^2*q
  obtain ⟨B,hb,hb',hmin⟩ := peel A w (2048*q^2)
  have hle := hb.trans ha
  refine ⟨B,hle,P,⟨hp,L,fun _ _ h => hbi (hle h),?_,?_⟩,?_⟩
  · intro i hi h
    exact ⟨by simpa only [w,if_pos h,val] using hmin i hi,
      (val_mono hle i).trans (hz i (mem_univ _))⟩
  · intro i hi h
    refine ⟨?_,(val_mono hle i).trans (hr i (support_mono hle hi) h)⟩
    have : w i ≤ 2048 * q^2 * val B i := hmin i hi
    rw [show w i = q^2*q from if_neg h] at this
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q^2)
    linarith only [this]
  · have hw : cost w A ≤ P * S.card + q^2 * (256 * G.edgeSet.ncard) :=
      cover_cost hl ha hat P
    have hhh : 7 * G.edgeSet.ncard ≤ 8 * A.edgeSet.ncard := by omega
    have h₁ := Nat.mul_le_mul_left (q^2) hhh
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1024 * q^2)
    linarith only [hb',hw,h₁,hs', Nat.zero_le (cost w B),Nat.zero_le (q^2*G.edgeSet.ncard)]

def Regular {V : Type} (q : ℕ) (H : SimpleGraph V) : Prop := ∃ P, RegularBand q P H

theorem regular_to_high (h : BandBound (@Regular)) : BandBound (@High) := by
  intro M
  obtain ⟨d,h⟩ := h (2*M)
  refine ⟨max 8 (max M d),?_⟩
  intro q hq n m G F hg hf
  by_contra! h'
  have hu : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard := by
    refine h'.le.trans (Nat.mul_le_mul_right _ ?_)
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : 0 < G.edgeSet.ncard := by by_contra! h₀; rw [Nat.eq_zero_of_le_zero h₀, mul_zero] at h'; omega
  obtain ⟨B,hb,P,hp,hbb⟩ := normalize (by omega) hg hf he hu
  have hh := h q (by omega) n m B F ⟨P,hp⟩ (hf.mono (.of_le hb))
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (M*q) hbb).trans (by
    rw [show M * q * (2 * B.edgeSet.ncard) = 2 * M * q * B.edgeSet.ncard by ring]
    exact hh))) h'

/- High-degree case. Balance, test finite random tables by counting,
and use the resulting dictionary to control rows with common neighbours. -/
section Balance
variable {X Y : Type} [Fintype X] [Fintype Y] {D H K t : ℕ}

def load (R : Y → Finset X) (S : Finset Y) (f : Y → Fin K) (x : X) (j : Fin K) :=
  ∑ y ∈ S, if x ∈ R y ∧ f y = j then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem load_sum (R : Y → Finset X) (S : Finset Y) (f : Y → Fin K)
    (x : X) : ∑ j, load R S f x j = (S.filter (fun y => x ∈ R y)).card := by
  simp only [load]
  rw [sum_comm]
  simp [ite_and, Finset.sum_ite_irrel, Finset.sum_boole]

omit [Fintype X] in
theorem balance (R : Y → Finset X)
    (hD : ∀ y, (R y).card ≤ D)
    (hH : ∀ x, (univ.filter (fun y => x ∈ R y)).card ≤ H)
    (ht : D * H < K * t) : ∃ f : Y → Fin K, ∀ x j, load R univ f x j ≤ t := by
  suffices hh : ∀ S : Finset Y, ∃ f : Y → Fin K, ∀ x j, load R S f x j ≤ t from hh univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hk : 0 < K := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht
    exact ⟨fun _ => ⟨0,hk⟩,by simp [load]⟩
  | @insert y S hy ih =>
    obtain ⟨f,hf⟩ := ih
    have hex : ∃ j, ∑ x ∈ R y, load R S f x j < t := by
      by_contra! h
      have hh := sum_le_sum (s := univ) (fun j _ => h j)
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_comm] at hh
      have he : ∑ x ∈ R y, ∑ j, load R S f x j ≤ D * H := calc
        _ ≤ ∑ _x ∈ R y, H := by
          refine sum_le_sum (fun x _ => ?_)
          rw [load_sum]
          exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hH x)
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD y)
      exact (not_le.mpr ht) (hh.trans he)
    obtain ⟨j,hj⟩ := hex
    let g := Function.update f y j
    refine ⟨g,fun x k => ?_⟩
    have he : load R (insert y S) g x k =
        (if x ∈ R y ∧ j = k then 1 else 0) + load R S f x k := by
      unfold load
      rw [sum_insert hy]
      congr 1
      · simp [g]
      · refine sum_congr rfl ?_
        intro z hz
        have hn : z ≠ y := by rintro rfl; contradiction
        simp [g,hn]
    rw [he]
    split_ifs with h
    · obtain ⟨hx,rfl⟩ := h
      have hh := (single_le_sum (f := fun x => load R S f x j)
        (fun _ _ => Nat.zero_le _) hx).trans_lt hj
      omega
    · simpa using hf x k

end Balance

section Tests
variable {X Y Ω I : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype I]

def hits (P : Ω → Prop) := univ.filter P
def count (P : Ω → Prop) := (hits P).card

theorem hit_mem {P : Ω → Prop} {x : Ω} : x ∈ hits P ↔ P x := by simp [hits]

theorem count_le {P Q : Ω → Prop} (h : ∀ i, P i → Q i) : count P ≤ count Q :=
  card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩)

theorem count_union (P : I → Ω → Prop) :
    count (fun x => ∃ i, P i x) ≤ ∑ i, count (P i) := by
  let B i := univ.filter (P i)
  have he : hits (fun x => ∃ i, P i x) ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨i,hi⟩ := hit_mem.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact (card_le_card he).trans card_biUnion_le

theorem count_restrict [DecidableEq X] (P : Ω → Prop) (S : Finset X) :
    count (fun f : X → Ω => ∀ x ∈ S, P (f x)) ≤
      (count P)^S.card * (Fintype.card Ω)^(Fintype.card X - S.card) := by
  let U := hits (fun f : X → Ω => ∀ x ∈ S, P (f x))
  let T := univ.filter P
  let g (f : U) : (S → T) × (↥(Sᶜ : Finset X) → Ω) :=
    (fun x => ⟨f.val x,mem_filter.mpr ⟨mem_univ _, (hit_mem.mp f.property) x x.property⟩⟩,
      fun x => f.val x)
  have hg : Function.Injective g := by
    intro f h he
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact congrArg (fun z => (z.1 ⟨x,hx⟩).val) he
    · exact congrArg (fun z => z.2 ⟨x,mem_compl.mpr hx⟩) he
  have hh := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun] at hh
  change U.card ≤ T.card ^ S.card * Fintype.card Ω ^ (Fintype.card X - S.card)
  simpa only [Fintype.card_coe,card_compl] using hh

theorem count_const [DecidableEq X] (S : Finset X) (b : Bool) :
    2^S.card * count (fun f : X → Bool => ∀ x ∈ S, f x = b) ≤ Fintype.card (X → Bool) := by
  have hh := count_restrict (fun i => i = b) S
  have he : count (fun i => i = b) = 1 := by
    have hh : hits (fun i => i = b) = {b} := by ext; simp [hit_mem]
    rw [count,hh,card_singleton]
  rw [he,one_pow,one_mul,Fintype.card_bool] at hh
  refine (Nat.mul_le_mul_left _ hh).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le (card_le_univ S), Fintype.card_fun, Fintype.card_bool]

theorem count_mono [DecidableEq X] (S : Finset X) {s : ℕ} (h : s ≤ S.card) :
    2^s * count (fun f : X → Bool => ∃ b, ∀ x ∈ S, f x = b) ≤
      2 * Fintype.card (X → Bool) := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (count_union (fun (b : Bool) (f : X → Bool) => ∀ x ∈ S, f x = b))).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun b _ => count_const S b)).trans_eq (by simp)

omit [Fintype Y] in
theorem count_swap (S : Finset Y) (P : Ω → Y → Prop) :
    ∑ x, (S.filter (P x)).card = ∑ y ∈ S, count (fun x => P x y) := by
  simp only [count,hits,Finset.card_filter]
  rw [sum_comm]

omit [Fintype Y] in
theorem count_tail (S : Finset Y) (P : Ω → Y → Prop) {D r : ℕ}
    (h : ∀ y ∈ S, D * r * count (fun x => P x y) ≤ Fintype.card Ω) :
    D * count (fun x => S.card < r * (S.filter (P x)).card) ≤ Fintype.card Ω := by
  by_cases hs : S.card = 0
  · have := card_eq_zero.mp hs
    simp [count,hits,this]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hs)
  let T := hits (fun x => S.card < r * (S.filter (P x)).card)
  calc
    _ = ∑ _x ∈ T, D * S.card := by simp only [T,count,sum_const,smul_eq_mul];ring
    _ ≤ ∑ x ∈ T, D * (r * (S.filter (P x)).card) := sum_le_sum (fun x hx =>
      Nat.mul_le_mul_left _ (hit_mem.mp hx).le)
    _ ≤ ∑ x, D * (r * (S.filter (P x)).card) := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ y ∈ S, D * r * count (fun x => P x y) := by
      rw [← mul_sum, ← mul_sum,count_swap, ← mul_sum,mul_assoc]
    _ ≤ ∑ _y ∈ S, Fintype.card Ω := sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

theorem many (K J : ℕ) {D : ℕ} (P : Ω → Prop) (h : D * count P ≤ Fintype.card Ω) :
    D^J * count (fun f : Fin K → Ω => J ≤ count (fun j => P (f j))) ≤
      K^J * Fintype.card (Fin K → Ω) := by
  let T := powersetCard J (univ : Finset (Fin K))
  let Q (S : T) (f : Fin K → Ω) := ∀ j ∈ S.val, P (f j)
  have he : count (fun f : Fin K → Ω => J ≤ count (fun j => P (f j))) ≤
      ∑ S, count (Q S) := by
    refine le_trans (count_le ?_) (count_union Q)
    intro f hf
    obtain ⟨S,hS,hJ⟩ := exists_subset_card_eq hf
    exact ⟨⟨S,mem_powersetCard.mpr ⟨subset_univ _,hJ⟩⟩,fun j hj => (hit_mem (P := fun j => P (f j))).mp (hS hj)⟩
  have hh (S : T) : D^J * count (Q S) ≤ Fintype.card (Fin K → Ω) := by
    have hc := (mem_powersetCard.mp S.property).2
    have ht := Nat.mul_le_mul_left (D^J) (count_restrict P S.val)
    rw [hc,← mul_assoc,← mul_pow] at ht
    refine ht.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h J)).trans_eq ?_)
    rw [← pow_add,Fintype.card_fun,Nat.add_sub_of_le (by rw [← hc]; exact card_le_univ S.val)]
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun S _ => hh S)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_coe]
  apply Nat.mul_le_mul_right
  simp only [T,card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

theorem few_failures (K J : ℕ) {D A : ℕ} (hd : 0 < D)
    (P : I → Ω → Prop) (h : ∀ i, D * count (P i) ≤ Fintype.card Ω)
    (hn : A * Fintype.card I * K^J ≤ D^J) :
    A * count (fun f : Fin K → Ω => ∃ i, J ≤ count (fun j => P i (f j))) ≤
      Fintype.card (Fin K → Ω) := by
  let Q (i : I) (f : Fin K → Ω) := J ≤ count (fun j => P i (f j))
  refine (Nat.mul_le_mul_left _ (count_union Q)).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hd J)
  have he : ∑ i, D^J * count (Q i) ≤
      ∑ _i : I, K^J * Fintype.card (Fin K → Ω) :=
    sum_le_sum (fun i _ => many K J (P i) (h i))
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at he
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ he).trans (by
    simp only [← mul_assoc]
    exact Nat.mul_le_mul_right _ hn)

omit [Fintype Y] in
theorem some_few [Nonempty Ω] (S : Finset Y) (P : Ω → Y → Prop) (A : ℕ)
    (h : ∀ y ∈ S, A * count (fun x => P x y) ≤ Fintype.card Ω) :
    ∃ x, A * (S.filter (P x)).card ≤ S.card := by
  by_contra! h'
  have he := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun x _ => h' x)
  rw [← mul_sum,count_swap, mul_sum,sum_const,card_univ,smul_eq_mul] at he
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  exact not_lt_of_ge hh he

def uniformRow (s : ℕ) (T : Finset X) (f : X → Bool) : Prop :=
  s ≤ T.card ∧ ∃ b, ∀ x ∈ T, f x = b

omit [Fintype Y] in
theorem single_row_test [DecidableEq X] (S : Finset Y) (T : Y → Finset X)
    {D r s : ℕ} (h : 2 * (D*r) ≤ 2^s) :
    D * count (fun f : X → Bool =>
      S.card < r * (S.filter (fun y => uniformRow s (T y) f)).card) ≤
      Fintype.card (X → Bool) := by
  refine count_tail S (fun f y => uniformRow s (T y) f) ?_
  intro y _
  by_cases hs : s ≤ (T y).card
  · have hh := count_mono (T y) hs
    have hc := count_le (P := fun f => uniformRow s (T y) f)
      (Q := fun f => ∃ b, ∀ x ∈ T y, f x = b) (fun _ hx => hx.2)
    have he := (Nat.mul_le_mul h hc).trans hh
    rw [mul_assoc] at he
    exact Nat.le_of_mul_le_mul_left he (by decide)
  · have hh : hits (fun f => uniformRow s (T y) f) = ∅ := by
      ext; simp [hit_mem,uniformRow,hs]
    simp [count,hh]

def badCoordinates (K s r : ℕ) (S : Finset Y) (T : Y → Finset X)
    (f : Fin K → X → Bool) := hits (fun j => S.card <
      r * (S.filter (fun y => uniformRow s (T y) (f j))).card)

def sel (S : Finset Y) (P : Y → Prop) := S.filter P
omit [Fintype Y] in
theorem mem_sel {S : Finset Y} {P : Y → Prop} {y : Y} : y ∈ sel S P ↔ y ∈ S ∧ P y := mem_filter

omit [Fintype Y] in
theorem dictionary [DecidableEq X] {Z : Type} (A : Z → Type) [∀ z, Fintype (A z)]
    (S : Finset Y) (c : Y → Z) (B : Z → Finset Y) (T : ∀ z, A z → Y → Finset X)
    {D r s K J : ℕ} (hd : 0 < D) (hs : 2 * (D*r) ≤ 2^s)
    (ha : ∀ z, 8 * Fintype.card (A z) * K^J ≤ D^J) :
    ∃ f : Fin K → X → Bool,
      8 * (sel S (fun y => ∃ a : A (c y),
        J ≤ (badCoordinates K s r (B (c y)) (T (c y) a) f).card)).card ≤ S.card := by
  let P (f : Fin K → X → Bool) (y : Y) := ∃ a : A (c y),
    J ≤ (badCoordinates K s r (B (c y)) (T (c y) a) f).card
  refine some_few S P 8 ?_
  intro y _
  let Q (a : A (c y)) (g : X → Bool) :=
    (B (c y)).card < r * ((B (c y)).filter (fun u => uniformRow s (T (c y) a u) g)).card
  exact few_failures K J hd Q (fun a => single_row_test (B (c y)) (T (c y) a) hs) (ha _)
end Tests

section WeightTests
variable {X Y Z : Type} {s J t K : ℕ}

theorem split_fib [Fintype Z] [DecidableEq Z] (A : Finset Y) (k : Y → Z) :
    ∑ i, (A.filter (fun y => k y = i)).card = A.card := by
  simp only [Finset.card_filter]
  rw [sum_comm]
  simp

theorem fiber_bound (S U : Finset Y) (T : Y → Finset X) (f : Fin K → X → Bool)
    (k : Y → Fin K) (hk : 0 < K)
    (hu : U ⊆ S) (hc : ∀ y ∈ U, uniformRow s (T y) (f (k y)))
    (hb : (badCoordinates K s (8*K) S T f).card ≤ J)
    (hl : ∀ j, (U.filter (fun y => k y = j)).card ≤ t) :
    8 * U.card ≤ S.card + 8 * J * t := by
  let B := badCoordinates K s (8*K) S T f
  have he (j : Fin K) :
      8*K * (U.filter (fun y => k y = j)).card ≤
        S.card + (if j ∈ B then 8*K*t else 0) := by
    split_ifs with hj
    · exact (Nat.mul_le_mul_left _ (hl j)).trans (Nat.le_add_left _ _)
    · have h' : 8*K * (S.filter (fun y => uniformRow s (T y) (f j))).card ≤ S.card := by
        exact le_of_not_gt (fun h => hj (hit_mem.mpr h))
      rw [add_zero]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) h'
      intro y hy
      obtain ⟨hy,hk⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hu hy,by rw [← hk]; exact hc y hy⟩
  have hh := sum_le_sum (s := univ) (fun j _ => he j)
  rw [← mul_sum,split_fib,sum_add_distrib,← sum_filter] at hh
  have hB : univ.filter (fun j => j ∈ B) = B := by ext; simp
  rw [hB,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_left _ hk
  have ht := Nat.mul_le_mul_right (8*K*t) (show B.card ≤ J from hb)
  linarith only [ht,hh]

theorem pow_slow (k L : ℕ) (hl : 0 < L) :
    ∀ᶠ n in atTop, n^k ≤ 2^(n/L) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2*k) (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop ((N+2*L)*L)] with n hn
  have hn' := (Nat.le_div_iff_mul_le hl).mpr hn
  have hc : n < (n/L+1)*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have he : n ≤ (n/L)^2 := by nlinarith
  have hh : (n/L)^(2*k) ≤ 2^(n/L) := by
    have hm := (div_lt_one (by positivity : 0 < (2:ℝ)^(n/L))).mp (hN (n/L) (by omega))
    exact_mod_cast hm.le
  rw [pow_mul] at hh
  exact (Nat.pow_le_pow_left he k).trans hh
end WeightTests

theorem dictionary_bound {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (A : Z → Type) [∀ z, Fintype (A z)] (S : Finset Y) (c : Y → Z)
    (T : ∀ z, A z → Y → Finset X) {D s K J : ℕ} (hk : 0 < K) (hd : 0 < D)
    (hs : 2 * (D*(8*K)) ≤ 2^s) (ha : ∀ z, 8 * Fintype.card (A z) * K^J ≤ D^J) :
    ∃ f : Fin K → X → Bool, ∀ U ⊆ S, ∀ (k : Y → Fin K) (t : ℕ),
      (∀ z, ∃ a : A z, ∀ y ∈ U, c y = z → uniformRow s (T z a y) (f (k y))) →
      (∀ z j, ((U.filter (fun y => c y = z)).filter (fun y => k y = j)).card ≤ t) →
      8 * U.card ≤ 2 * S.card + Fintype.card Z * (8 * J * t) := by
  let B (z : Z) := S.filter (fun y => c y = z)
  obtain ⟨f,hf⟩ := dictionary A S c B T hd hs ha
  let P (z : Z) := ∃ a : A z, J ≤ (badCoordinates K s (8*K) (B z) (T z a) f).card
  let W := sel S (fun y => P (c y))
  have hw : 8 * W.card ≤ S.card := hf
  refine ⟨f,?_⟩
  intro U hu k t hU hl
  have he (z : Z) :
      8 * (U.filter (fun y => c y = z)).card ≤ (B z).card +
        8 * (W.filter (fun y => c y = z)).card + 8 * J * t := by
    by_cases hz : P z
    · have h : U.filter (fun y => c y = z) ⊆ W.filter (fun y => c y = z) := by
        intro y hy
        obtain ⟨he,hc⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_sel.mpr ⟨hu he,hc.symm ▸ hz⟩,hc⟩
      have := card_le_card h
      omega
    · obtain ⟨a,h⟩ := hU z
      have hb : (badCoordinates K s (8*K) (B z) (T z a) f).card ≤ J :=
        le_of_not_ge (fun hh => hz ⟨a,hh⟩)
      have := fiber_bound (B z) _ (T z a) f k hk (filter_subset_filter _ hu)
        (fun y hy => h y (mem_filter.mp hy).1 (mem_filter.mp hy).2) hb (hl z)
      omega
  have h := sum_le_sum (s := univ) (fun z _ => he z)
  unfold B at h
  rw [← mul_sum,split_fib,sum_add_distrib,sum_add_distrib,split_fib,← mul_sum,
    split_fib,sum_const,card_univ,smul_eq_mul] at h
  omega

theorem dictionary_size {q a : ℕ} (hq : 16 ≤ q) (ha : a ≤ q^32) :
    8 * (q^240+1)^a * (q^132)^(q^40) ≤ (q^134)^(q^40) := by
  have hq' : 0 < q := by omega
  have hh : q^240+1 ≤ q^241 := by
    rw [show (241:ℕ) = 240+1 from rfl, pow_succ q 240]
    have := Nat.mul_le_mul_left (q^240) hq
    have hp : 0 < q^240 := pow_pos hq' _
    omega
  have h₀ : 1 + 241 * a ≤ 2*q^40 := by
    have := Nat.mul_le_mul_right (q^32) (by nlinarith : 242 ≤ q^2)
    rw [←pow_add] at this
    have hh := Nat.pow_le_pow_right hq' (by decide : 2+32 ≤ 40)
    have hp : 0 < q^32 := pow_pos hq' _
    omega
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (by simpa using (by omega : 8 ≤ q) : 8 ≤ q^1) (Nat.pow_le_pow_left hh a))) ?_
  rw [←pow_mul,←pow_add,←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right hq' (by omega)

theorem dictionary_extra {q P a b : ℕ} (hq : 16 ≤ q) (hp : 0 < P) (ha : P * a ≤ q^5*b) :
    a * (8 * q^40 * (P/q^50)) ≤ b := by
  have h : 8 * q^40 * q^5 ≤ q^50 := calc
    _ ≤ q^1 * q^40 * q^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp; omega))
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by decide)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (P*a)*(8*q^40*(P/q^50)) := by ring
    _ ≤ (q^5*b)*(8*q^40*(P/q^50)) := Nat.mul_le_mul_right _ ha
    _ = (8*q^40*q^5)*(P/q^50)*b := by ring
    _ ≤ q^50*(P/q^50)*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem balance_size {q P : ℕ} (hq : 16 ≤ q) (hp : q^209 ≤ P) :
    q^40 * (q^40 * P) < q^132 * (P/q^50) := by
  have hq' : 0 < q := by omega
  have h : q^50 ≤ P := (Nat.pow_le_pow_right hq' (by decide)).trans hp
  have h₁ : 2*P ≤ q^52*(P/q^50) := by
    rw [show (52 : ℕ) = 2+50 from rfl,pow_add,mul_assoc]
    have h₂ : P < (P/q^50+1)*q^50 :=
      (Nat.div_lt_iff_lt_mul (pow_pos hq' _)).mp (Nat.lt_succ_self _)
    have h₃ : 1 ≤ P/q^50 := (Nat.le_div_iff_mul_le (pow_pos hq' _)).mpr (by simpa)
    have h₄ := Nat.mul_le_mul_left (q^50) h₃
    have h₅ := Nat.mul_le_mul_right (q^50*(P/q^50)) (by nlinarith : 4 ≤ q^2)
    linarith only [h₂,h₄,h₅]
  rw [←mul_assoc,←pow_add,show (132 : ℕ) = (40+40)+52 from rfl,pow_add q (40+40) 52,mul_assoc]
  have hP : 0 < P := (pow_pos hq' _).trans_le h
  exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hq' _)

theorem ready_dictionary {Y X Z : Type} [Fintype Z] [DecidableEq Z] {q P : ℕ}
    (S : Finset Y) (c : Y → Z) (A : Z → Finset X)
    (T : ∀ z, (↥(A z) → Option (Fin (q^240))) → Y → Finset (Fin (q^240)))
    (hq : 16 ≤ q) (hp : 0 < P) (hs : q^267 ≤ 2^(q/16384))
    (ha : ∀ z, (A z).card ≤ q^32) (he : P * Fintype.card Z ≤ q^5 * S.card) :
    ∃ f : Fin (q^132) → Fin (q^240) → Bool, ∀ U ⊆ S, ∀ k : Y → Fin (q^132),
      (∀ z, ∃ a : ↥(A z) → Option (Fin (q^240)), ∀ y ∈ U, c y = z →
        uniformRow (q/16384) (T z a y) (f (k y))) →
      (∀ z j, ((U.filter (fun y => c y = z)).filter (fun y => k y = j)).card ≤ P/q^50) →
      8 * U.card ≤ 3 * S.card := by
  have hn : 2 * (q^134*(8*q^132)) ≤ 2^(q/16384) := by
    refine le_trans ?_ hs
    rw [show 2 * (q^134*(8*q^132)) = 16 * (q^134*q^132) by ring,←pow_add]
    exact (Nat.mul_le_mul_right _ hq).trans_eq (by rw [←pow_succ'])
  let A' (z : Z) := ↥(A z) → Option (Fin (q^240))
  have hq' : 0 < q := by omega
  have ht (z) : 8 * Fintype.card (A' z) * (q^132)^(q^40) ≤ (q^134)^(q^40) := by
    simp only [A',Fintype.card_fun,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
    exact dictionary_size hq (ha z)
  obtain ⟨f,hf⟩ := dictionary_bound A' S c T (pow_pos hq' 132) (pow_pos hq' 134) hn ht
  refine ⟨f,fun U hu k h₁ h₂ => ?_⟩
  have hhh := hf U hu k (P/q^50) h₁ h₂
  have := dictionary_extra hq hp he
  omega

section Balls
variable {X Y : Type} [Fintype X] [Fintype Y]

def col (R : Y → Finset X) (x : X) := sel univ (fun y => x ∈ R y)
def common (R : Y → Finset X) (x z : X) := sel (col R x) (fun y => z ∈ R y)
def ball (R : Y → Finset X) (d P : ℕ) (x : X) :=
  sel univ (fun z => P ≤ d * (common R x z).card)

omit [Fintype X] in
theorem mem_col {R : Y → Finset X} {x : X} {y : Y} :
    y ∈ col R x ↔ x ∈ R y := by simp [col,mem_sel]

omit [Fintype X] in
theorem mem_common {R : Y → Finset X} {x z : X} {y : Y} :
    y ∈ common R x z ↔ x ∈ R y ∧ z ∈ R y := by simp [common,mem_sel,mem_col]

theorem mem_ball {R : Y → Finset X} {x z : X} {d P : ℕ} :
    z ∈ ball R d P x ↔ P ≤ d * (common R x z).card := by simp [ball,mem_sel]

theorem ball_symm (R : Y → Finset X) (d P : ℕ) {x z : X} :
    z ∈ ball R d P x → x ∈ ball R d P z := by
  have hh : common R x z = common R z x := by ext; simp [mem_common,and_comm]
  rw [mem_ball,mem_ball,hh]
  exact id

theorem common_sum (R : Y → Finset X) (x : X) :
    ∑ z, (common R x z).card = ∑ y ∈ col R x, (R y).card := by
  have he (y : Y) : count (fun z => z ∈ R y) = (R y).card := by
    have hh : hits (fun z => z ∈ R y) = R y := by ext; simp [hit_mem]
    rw [count,hh]
  simp_rw [←he]
  exact count_swap (col R x) (fun z y => z ∈ R y)

theorem ball_size (R : Y → Finset X) (d P : ℕ) {D H : ℕ}
    (hd : ∀ y, (R y).card ≤ D) (hh : ∀ x, (col R x).card ≤ H) (x : X) :
    P * (ball R d P x).card ≤ d * (H * D) := by
  calc
    _ = ∑ _z ∈ ball R d P x, P := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ ball R d P x, d * (common R x z).card :=
      sum_le_sum (fun _ hz => mem_ball.mp hz)
    _ ≤ ∑ z, d * (common R x z).card := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := by
      rw [←mul_sum,common_sum]
      apply Nat.mul_le_mul_left
      refine (sum_le_sum (fun y _ => hd y)).trans ?_
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hh x)

theorem separated {K : ℕ} (T : X → Finset X) (hk : 0 < K)
    (ht : ∀ x, (T x).card < K) (hs : ∀ ⦃x z⦄, z ∈ T x → x ∈ T z) :
    ∃ c : X → Fin K, ∀ ⦃x z⦄, z ∈ T x → x ≠ z → c x ≠ c z := by
  suffices hh : ∀ S : Finset X, ∃ c : X → Fin K,
      ∀ x ∈ S, ∀ z ∈ S, z ∈ T x → x ≠ z → c x ≠ c z by
    obtain ⟨c,hc⟩ := hh univ
    exact ⟨c,fun x z => hc x (mem_univ _) z (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hk⟩,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨c,hc⟩ := ih
    have hex : ∃ a, a ∉ (T x).image c := by
      by_contra! h
      have hh := card_le_card (show univ ⊆ (T x).image c from fun i _ => h i)
      rw [card_univ,Fintype.card_fin] at hh
      exact (not_le.mpr (card_image_le.trans_lt (ht x))) hh
    obtain ⟨a,ha⟩ := hex
    refine ⟨Function.update c x a,?_⟩
    intro i hi j hj h he
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · contradiction
    · rw [Function.update_self,Function.update_of_ne he.symm]
      exact fun he => ha (mem_image.mpr ⟨j,h,he.symm⟩)
    · rw [Function.update_self,Function.update_of_ne he]
      exact fun he => ha (mem_image.mpr ⟨i,hs h,he⟩)
    · have hix : i ≠ x := by rintro rfl; contradiction
      have hjx : j ≠ x := by rintro rfl; contradiction
      rw [Function.update_of_ne hix,Function.update_of_ne hjx]
      exact hc i hi j hj h he

theorem ball_labels (R : Y → Finset X) (d P N K : ℕ)
    (hn : ∀ x, (ball R d P x).card ≤ N) (hk : N*N < K) :
    ∃ c : X → Fin K, ∀ x, Set.InjOn c ↑(ball R d P x) := by
  let T (x : X) := (ball R d P x).biUnion (ball R d P)
  have ht (x : X) : (T x).card < K := by
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) hk
    refine (sum_le_sum (fun y _ => hn y)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hn _)
  have hs : ∀ ⦃x z⦄, z ∈ T x → x ∈ T z := by
    intro x z h
    obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨u,ball_symm _ _ _ hu',ball_symm _ _ _ hu⟩
  obtain ⟨c,hc⟩ := separated T (Nat.zero_lt_of_lt hk) ht hs
  refine ⟨c,fun x i hi j hj h => ?_⟩
  exact by_contradiction (fun hh => hc (mem_biUnion.mpr
    ⟨x,ball_symm _ _ _ hi,hj⟩) hh h)

end Balls

theorem host_schedule {X Y : Type} [Fintype X] [Fintype Y] (R : Y → Finset X)
    {q P : ℕ} (hq : 16 ≤ q) (hp : q^209 ≤ P)
    (hd : ∀ y, (R y).card ≤ q^40) (hh : ∀ x, (col R x).card ≤ q^40*P) :
    ∃ (l : X → Fin (q^240)) (k : Y → Fin (q^132)),
      (∀ x, Set.InjOn l ↑(ball R (2*q^30) P x)) ∧
      ∀ x j, ((col R x).filter (fun y => k y = j)).card ≤ P/q^50 := by
  have hq' : 0 < q := by omega
  have hn (x : X) : (ball R (2*q^30) P x).card ≤ q^111 := by
    apply Nat.le_of_mul_le_mul_left _ ((pow_pos hq' _).trans_le hp)
    refine (ball_size R _ _ hd hh x).trans ?_
    have h := Nat.mul_le_mul_right (q^30*(q^40*P*q^40)) (by omega : 2 ≤ q)
    linarith only [h]
  obtain ⟨l,hl⟩ := ball_labels R _ _ _ (q^240) hn
    (by rw [←pow_add]; exact Nat.pow_lt_pow_right (by omega) (by decide))
  have hh' (x : X) : (univ.filter (fun y => x ∈ R y)).card ≤ q^40*P := by
    rw [show univ.filter (fun y => x ∈ R y) = col R x from by ext; simp [mem_col]]
    exact hh x
  obtain ⟨k,hk⟩ := balance R hd hh' (balance_size hq hp)
  refine ⟨l,k,hl,fun x j => ?_⟩
  have he : (col R x).filter (fun y => k y = j) =
      univ.filter (fun y => x ∈ R y ∧ k y = j) := by ext; simp [mem_col]
  rw [he,Finset.card_filter]
  exact hk x j

section DictionaryCore
variable {X Y Z W : Type} [Fintype W] [DecidableEq X] [Fintype X] [Fintype Y]

def testRows {N : ℕ} (R : Y → Finset X) (A : Z → Finset X) (z : Z)
    (a : ↥(A z) → Option (Fin N)) (y : Y) : Finset (Fin N) :=
  sel univ (fun j => ∃ v : ↥(A z), v.val ∈ R y ∧ a v = some j)

omit [Fintype W] [Fintype X] [Fintype Y] in
theorem test_image {N : ℕ} (R : Y → Finset X) (A : Z → Finset X) (z : Z)
    (f : X → Fin N) (y : Y) :
    testRows R A z (fun v => some (f v.val)) y = (R y ∩ A z).image f := by
  ext i
  simp only [testRows,mem_sel,mem_univ,true_and,Option.some.injEq,mem_image,mem_inter]
  exact ⟨fun ⟨v,hv,he⟩ => ⟨v.val,⟨hv,v.property⟩,he⟩,
    fun ⟨v,⟨hv,ha⟩,he⟩ => ⟨⟨v,ha⟩,hv,he⟩⟩

omit [DecidableEq X] in
theorem common_transfer [Fintype Z] (R : Y → Finset X) (B : Z → Finset W)
    (f : X → W) (g : Y → Z) (hg : Function.Injective g) (U : Finset Y)
    (hu : ∀ i ∈ U, ∀ x ∈ R i, f x ∈ B (g i))
    {x v : X} {d P : ℕ} (h : v ∈ ball R d P x)
    (hs : 2*d*((col R x) \ U).card ≤ P) :
    f v ∈ ball B (2*d) P (f x) := by
  have hh : (common R x v ∩ U).image g ⊆ common B (f x) (f v) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hc,hu'⟩ := mem_inter.mp hj
    obtain ⟨hx,hv⟩ := mem_common.mp hc
    exact mem_common.mpr ⟨hu j hu' x hx,hu j hu' v hv⟩
  have hk := card_le_card hh
  rw [card_image_of_injective _ hg] at hk
  have hl : common R x v ⊆ (common R x v ∩ U) ∪ ((col R x) \ U) := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_col.mpr (mem_common.mp hi).1,h⟩)
  have he := (card_le_card hl).trans (card_union_le _ _)
  have hm := Nat.mul_le_mul_left d (he.trans (Nat.add_le_add_right hk _))
  apply mem_ball.mpr
  have := mem_ball.mp h
  linarith only [hm,this,hs]
end DictionaryCore

theorem dictionary_painted {X Y Z W : Type} [Fintype W] [Fintype Z] [DecidableEq Z]
    [DecidableEq X] [Fintype X] [Fintype Y]
    (R : Y → Finset X) (B : W → Finset W) (S : Finset Y) (c : Y → Z) (center : Z → X)
    {q P : ℕ} (hq : 16 ≤ q) (hp : q^209 ≤ P) (hs : q^267 ≤ 2^(q/16384))
    (hr : ∀ y, (R y).card ≤ 2*q) (hR : ∀ x, (col R x).card ≤ P)
    (hd : ∀ y, (B y).card ≤ q^40) (hh : ∀ x, (col B x).card ≤ q^40*P)
    (he : P * Fintype.card Z ≤ q^5 * S.card) :
    ∃ paint : W → W → Bool, ∀ (f : X → W) (g : Y → W), Function.Injective f →
      Function.Injective g → ∀ A : Finset Y, (∀ y ∈ A, ∀ x ∈ R y, f x ∈ B (g y)) →
      ∀ U ⊆ S, U ⊆ A → (∀ y ∈ U, center (c y) ∈ R y ∧
        q/16384 ≤ (R y ∩ ball R (q^30) P (center (c y))).card ∧
        2*q^30 * (col R (center (c y)) \ A).card ≤ P) →
      (∀ y ∈ U, ∃ b, ∀ x ∈ R y, paint (f x) (g y) = b) → 8 * U.card ≤ 3 * S.card := by
  let T (z : Z) := ball R (q^30) P (center z)
  have hq' : 0 < q := by omega
  have hp' : 0 < P := (pow_pos hq' _).trans_le hp
  have ht (z) : (T z).card ≤ q^32 := by
    apply Nat.le_of_mul_le_mul_left _ hp'
    refine (ball_size R _ _ hr hR (center z)).trans ?_
    have h := Nat.mul_le_mul_right (q^31*P) (by omega : 2 ≤ q)
    linarith only [h]
  obtain ⟨l,k,hl,hk⟩ := host_schedule B hq hp hd hh
  obtain ⟨F,hF⟩ := ready_dictionary S c T (testRows R T) hq hp' hs ht he
  refine ⟨fun x y => F (k y) (l x),?_⟩
  intro f g hf hg A ha U hu hu' hc hm
  refine hF U hu (fun y => k (g y)) ?_ ?_
  · intro z
    refine ⟨fun v => some (l (f v.val)),?_⟩
    intro y hy hz
    subst z
    rw [test_image R T _ (fun x => l (f x))]
    obtain ⟨_,h₁,h₂⟩ := hc y hy
    have hin : Set.InjOn (fun x => l (f x)) ↑(R y ∩ T (c y)) := by
      intro i hi j hj hij
      exact hf (hl _ (common_transfer R B f g hg A ha (mem_inter.mp hi).2 h₂)
        (common_transfer R B f g hg A ha (mem_inter.mp hj).2 h₂) hij)
    obtain ⟨b,hb⟩ := hm y hy
    refine ⟨by rw [card_image_of_injOn hin]; exact h₁,b,?_⟩
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact hb x (mem_inter.mp hx).1
  · intro z j
    let D := (U.filter (fun y => c y = z)).filter (fun y => k (g y) = j)
    have hsub : D.image g ⊆ (col B (f (center z))).filter (fun y => k y = j) := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨hy,hk⟩ := mem_filter.mp hy
      obtain ⟨hy₁,hz⟩ := mem_filter.mp hy
      subst z
      exact mem_filter.mpr ⟨mem_col.mpr (ha y (hu' hy₁) _ (hc y hy₁).1),hk⟩
    exact (card_image_of_injective D hg).symm.le.trans ((card_le_card hsub).trans (hk _ _))

section Spill
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem lost_sum (R : Y → Finset X) (S A : Finset Y) (hs : ∀ y x, x ∈ R y → y ∈ S) :
    ∑ x, (col R x \ A).card = ∑ y ∈ S \ A, (R y).card := by
  have he (y : Y) : count (fun x => x ∈ R y) = (R y).card := by
    have hh : hits (fun x => x ∈ R y) = R y := by ext; simp [hit_mem]
    rw [count,hh]
  simp_rw [←he]
  refine Eq.trans ?_ (count_swap (S \ A) (fun x y => x ∈ R y))
  apply sum_congr rfl
  intro x _
  apply congrArg Finset.card
  apply Finset.ext
  intro y
  change y ∈ col R x \ A ↔ y ∈ sel (S \ A) (fun y => x ∈ R y)
  rw [Finset.mem_sdiff,mem_col,mem_sel,Finset.mem_sdiff]
  exact ⟨fun ⟨hx,hy⟩ => ⟨⟨hs y x hx,hy⟩,hx⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem spill (R : Y → Finset X) (S A : Finset Y) {q P : ℕ}
    (hs : ∀ y x, x ∈ R y → y ∈ S) (hr : ∀ y, (R y).card ≤ 2*q)
    (hR : ∀ x, (col R x).card ≤ P) :
    ∃ B : Finset Y, B.card ≤ (2*q^30) * ((S \ A).card * (2*q)) ∧
      ∀ y ∉ B, ∀ x ∈ R y, 2*q^30 * (col R x \ A).card ≤ P := by
  let T := sel univ (fun x => P < 2*q^30 * (col R x \ A).card)
  refine ⟨T.biUnion (col R),?_,?_⟩
  · calc
      _ ≤ ∑ x ∈ T, (col R x).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ T, 2*q^30 * (col R x \ A).card := by
        exact sum_le_sum (fun x hx => (hR x).trans (mem_sel.mp hx).2.le)
      _ ≤ ∑ x, 2*q^30 * (col R x \ A).card := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by
        rw [←mul_sum,lost_sum R S A hs]
        apply Nat.mul_le_mul_left
        refine (sum_le_sum (fun y _ => hr y)).trans ?_
        rw [sum_const,smul_eq_mul]
  · intro y hy x hx
    by_contra! h
    exact hy (mem_biUnion.mpr ⟨x,mem_sel.mpr ⟨mem_univ _,h⟩,mem_col.mpr hx⟩)

theorem spill_bound {q a b s : ℕ} (hq : 16 ≤ q) (ha : q^40*a ≤ 8*q^3*s)
    (hb : b ≤ 2*q^30*(a*(2*q))) : 16 * (a + b) ≤ s := by
  have h₀ : 16 * (a+b) ≤ q^33*a := by
    have h₁ := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by omega : 0 < q)
      (by decide : 0 ≤ 31))
    have h₂ := Nat.mul_le_mul_right (q^31*a) (by nlinarith : 80 ≤ q^2)
    rw [pow_zero,one_mul] at h₁
    linarith only [hb,h₁,h₂]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < q) 7)
  have he := Nat.mul_le_mul_left (q^7) h₀
  have h₁ := Nat.mul_le_mul_right (q^3*s) (by omega : 8 ≤ q)
  have h₂ := Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 4 ≤ 7))
  linarith only [he,ha,h₁,h₂]
end Spill

theorem dictionary_trim {X Y Z W : Type} [Fintype W] [Fintype Z] [DecidableEq Z]
    [DecidableEq X] [Fintype X] [Fintype Y]
    (R : Y → Finset X) (B : W → Finset W) (S : Finset Y) (c : Y → Z) (center : Z → X)
    {q P : ℕ} (hq : 16 ≤ q) (hp : q^209 ≤ P) (hs : q^267 ≤ 2^(q/16384))
    (hr : ∀ y, (R y).card ≤ 2*q) (hR : ∀ x, (col R x).card ≤ P)
    (hd : ∀ y, (B y).card ≤ q^40) (hh : ∀ x, (col B x).card ≤ q^40*P)
    (he : P * Fintype.card Z ≤ q^5 * S.card) (hS : ∀ y x, x ∈ R y → y ∈ S) :
    ∃ paint : W → W → Bool, ∀ (f : X → W) (g : Y → W), Function.Injective f →
      Function.Injective g → ∀ A : Finset Y, (∀ y ∈ A, ∀ x ∈ R y, f x ∈ B (g y)) →
      q^40 * (S \ A).card ≤ 8*q^3*S.card →
      (∀ y ∈ A, ∃ b, ∀ x ∈ R y, paint (f x) (g y) = b) →
      ∀ C ⊆ S, (∀ y ∈ C, center (c y) ∈ R y ∧
        q/16384 ≤ (R y ∩ ball R (q^30) P (center (c y))).card) → 16*C.card ≤ 7*S.card := by
  obtain ⟨paint,hpaint⟩ := dictionary_painted R B S c center hq hp hs hr hR hd hh he
  refine ⟨paint,?_⟩
  intro f g hf hg A ha hA hm C hc hC
  obtain ⟨B,hb,hb'⟩ := spill R S A hS hr hR
  let U := (C ∩ A) \ B
  have hu : U ⊆ C := fun _ hy => (mem_inter.mp (mem_sdiff.mp hy).1).1
  have hu' : U ⊆ A := fun _ hy => (mem_inter.mp (mem_sdiff.mp hy).1).2
  have hu'' : C ⊆ U ∪ ((S \ A) ∪ B) := by
    intro y hy
    by_cases h : y ∈ B
    · exact mem_union_right _ (mem_union_right _ h)
    by_cases h' : y ∈ A
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy,h'⟩,h⟩)
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hc hy,h'⟩))
  have h₁ := hpaint f g hf hg A ha U (hu.trans hc) hu' (fun y hy =>
    ⟨(hC y (hu hy)).1,(hC y (hu hy)).2,
      hb' _ (mem_sdiff.mp hy).2 _ (hC y (hu hy)).1⟩) (fun y hy => hm y (hu' hy))
  have h₂ := spill_bound hq hA hb
  have h₃ := (card_le_card hu'').trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  omega

def strip (F : SimpleGraph V) (D H : ℕ) (u : V) :=
  sel univ (fun v => F.Adj u v ∧ val F u ≤ D ∧ D < val F v ∧ val F v ≤ H)

theorem mem_strip {F : SimpleGraph V} {D H : ℕ} {u v : V} :
    v ∈ strip F D H u ↔ F.Adj u v ∧ val F u ≤ D ∧ D < val F v ∧ val F v ≤ H := by
  simp [strip,mem_sel]

theorem strip_row (F : SimpleGraph V) (D H : ℕ) (u : V) :
    (strip F D H u).card ≤ D := by
  by_cases hu : val F u ≤ D
  · rw [val_eq,←card_neighborFinset_eq_degree] at hu
    exact (card_le_card (fun v hv => (mem_neighborFinset _ _ _).mpr
      (mem_strip.mp hv).1 : strip F D H u ⊆ F.neighborFinset u)).trans hu
  · have hh : strip F D H u = ∅ := by ext; simp [mem_strip,hu]
    simp [hh]

theorem strip_col (F : SimpleGraph V) (D H : ℕ) (v : V) :
    (col (strip F D H) v).card ≤ H := by
  by_cases hv : val F v ≤ H
  · rw [val_eq,←card_neighborFinset_eq_degree] at hv
    exact (card_le_card (fun u hu => (mem_neighborFinset _ _ _).mpr
      (mem_strip.mp (mem_col.mp hu)).1.symm : col (strip F D H) v ⊆ F.neighborFinset v)).trans hv
  · have hh : col (strip F D H) v = ∅ := by ext; simp [mem_col,mem_strip,hv]
    simp [hh]

def paintG (F : SimpleGraph V) (D : ℕ) (p : V → V → Bool) : SimpleGraph V where
  Adj i j := F.Adj i j ∧
    ((D < val F i ∧ val F j ≤ D ∧ p i j = true) ∨
     (D < val F j ∧ val F i ≤ D ∧ p j i = true))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem paint_case [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} (h : Hosts F G)
    (D : ℕ) (p : W → W → Bool) :
    ∃ (f : G.Copy F) (b : Bool), ∀ ⦃x y⦄, G.Adj x y →
      D < val F (f x) → val F (f y) ≤ D → p (f x) (f y) = b := by
  let R := paintG F D p
  have hr : R ≤ F := fun _ _ h => h.1
  rcases h R hr with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · refine ⟨(SimpleGraph.Copy.ofLE R F hr).comp f,true,?_⟩
    intro x y he hx hy
    change val F (f y) ≤ D at hy
    rcases (f.toHom.map_adj he).2 with hh | hh
    · exact hh.2.2
    exact (not_lt_of_ge hy hh.1).elim
  · refine ⟨(SimpleGraph.Copy.ofLE _ F sdiff_le).comp f,false,?_⟩
    intro x y he hx hy
    obtain ⟨e,ne⟩ := (sdiff_adj _ _ _ _).mp (f.toHom.map_adj he)
    exact Bool.eq_false_iff.mpr (fun hh => ne ⟨e,Or.inl ⟨hx,hy,hh⟩⟩)

def rows (G : SimpleGraph V) (L : V → Prop) (y : V) :=
  sel univ (fun x => ¬L y ∧ G.Adj y x)

theorem mem_rows {G : SimpleGraph V} {L : V → Prop} {x y : V} :
    x ∈ rows G L y ↔ ¬L y ∧ G.Adj y x := by simp [rows,mem_sel]

theorem rows_val {G : SimpleGraph V} {L : V → Prop} {y : V} (h : ¬L y) :
    (rows G L y).card = val G y := by
  rw [val_eq,←card_neighborFinset_eq_degree]
  congr 1
  ext
  simp [mem_rows,h]

def side (G : SimpleGraph V) (P : V → Prop) := sel (active G) P
theorem mem_side {G : SimpleGraph V} {P : V → Prop} {x : V} :
    x ∈ side G P ↔ x ∈ G.support ∧ P x := by simp [side,mem_sel,mem_active]

theorem row_side {G : SimpleGraph V} {L : V → Prop} {x y : V}
    (bi : ∀ ⦃v u⦄, G.Adj v u → (L v ↔ ¬L u))
    (h : x ∈ rows G L y) : y ∈ side G (fun z => ¬ L z) ∧ x ∈ side G L := by
  obtain ⟨hl,he⟩ := mem_rows.mp h
  exact ⟨mem_side.mpr ⟨(mem_support _).mpr ⟨x,he⟩,hl⟩,
    mem_side.mpr ⟨(mem_support _).mpr ⟨y,he.symm⟩,(bi he.symm).mpr hl⟩⟩

theorem col_val {G : SimpleGraph V} {L : V → Prop} {x : V}
    (bi : ∀ ⦃v u⦄, G.Adj v u → (L v ↔ ¬L u)) (h : L x) :
    (col (rows G L) x).card = val G x := by
  rw [val_eq,←card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [mem_col,mem_rows,mem_neighborFinset]
  exact ⟨fun h => h.2.symm,fun he => ⟨(bi he).mp h,he.symm⟩⟩

theorem order_right {G : SimpleGraph V} {L : V → Prop} {q : ℕ}
    (bi : ∀ ⦃v u⦄, G.Adj v u → (L v ↔ ¬L u))
    (hr : ∀ v ∈ G.support, ¬L v → val G v ≤ 2*q) :
    G.edgeSet.ncard ≤ 2*q * (side G (fun z => ¬L z)).card := by
  let S := side G (fun z => ¬ L z)
  have hc : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∨ y ∈ S := by
    intro x y he
    by_cases h : L x
    · exact Or.inr (mem_side.mpr ⟨(mem_support _).mpr ⟨_,he.symm⟩,(bi he).mp h⟩)
    exact Or.inl (mem_side.mpr ⟨(mem_support _).mpr ⟨_,he⟩,h⟩)
  refine (cover_bound G S hc).trans ?_
  refine (sum_le_sum (g := fun _ => 2*q) (fun v hv =>
    hr v (mem_side.mp hv).1 (mem_side.mp hv).2)).trans_eq ?_
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

theorem expensive [Fintype W] (F : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f) (D : ℕ) :
    D * (sel univ (fun i => D < val F (f i))).card ≤ 2 * F.edgeSet.ncard := by
  let S := sel univ (fun i => D < val F (f i))
  calc
    _ = ∑ _v ∈ S, D := by simp [S,Nat.mul_comm]
    _ ≤ ∑ v ∈ S, val F (f v) := sum_le_sum (fun i hi => (mem_sel.mp hi).2.le)
    _ = ∑ x ∈ S.image f, val F x := (sum_image hf.injOn).symm
    _ ≤ _ := val_total_le _ _

theorem clip [Fintype W] (F : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f) (R : V → Finset V) (S : Finset V) {D P : ℕ}
    (hR : ∀ x, (col R x).card ≤ P) :
    ∃ A ⊆ S, D * (S \ A).card ≤ 4 * F.edgeSet.ncard ∧
      ∀ y ∈ A, val F (f y) ≤ D ∧ ∀ x ∈ R y, val F (f x) ≤ D*P := by
  let U := sel univ (fun i => D < val F (f i))
  let T := sel univ (fun i => D*P < val F (f i))
  let B := T.biUnion (col R)
  have he : B.card ≤ P * T.card := by
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => hR x)).trans_eq ?_)
    rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have hu : D*U.card ≤ 2*F.edgeSet.ncard := expensive F f hf _
  have ht : D*P*T.card ≤ 2*F.edgeSet.ncard := expensive F f hf _
  refine ⟨S \ (U ∪ B),sdiff_subset,?_,?_⟩
  · have hh : S \ (S \ (U ∪ B)) ⊆ U ∪ B := by
      intro i hi
      obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
      exact by_contradiction (fun h => hh (mem_sdiff.mpr ⟨hi,h⟩))
    refine (Nat.mul_le_mul_left _ ((card_le_card hh).trans (card_union_le _ _))).trans ?_
    have := Nat.mul_le_mul_left D he
    rw [←mul_assoc] at this
    rw [mul_add]
    omega
  · intro y hy
    have hh := (mem_sdiff.mp hy).2
    exact ⟨le_of_not_gt (fun h => hh (mem_union_left _
      (mem_sel.mpr ⟨mem_univ _,h⟩))),fun x hx => le_of_not_gt
      (fun h => hh (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sel.mpr ⟨mem_univ _,h⟩,mem_col.mpr hx⟩)))⟩

structure RegularData (q P : ℕ) (G : SimpleGraph V) (L : V → Prop) : Prop where
  large : 16384 ≤ q
  ample : q^209 ≤ P
  bi : ∀ ⦃v u⦄, G.Adj v u → (L v ↔ ¬L u)
  left : ∀ v ∈ G.support, L v → P ≤ 2048 * q^2 * val G v ∧ val G v ≤ P
  right : ∀ v ∈ G.support, ¬L v → q ≤ 2048 * val G v ∧ val G v ≤ 2*q

namespace RegularData
variable {q P : ℕ} {G : SimpleGraph V} {L : V → Prop}

theorem row (r : RegularData q P G L) (y : V) : (rows G L y).card ≤ 2*q := by
  by_cases h : (rows G L y).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hy,h'⟩ := mem_side.mp (row_side r.bi hx).1
    rw [rows_val h']
    exact (r.right _ hy h').2
  simp [not_nonempty_iff_eq_empty.mp h]

theorem column (r : RegularData q P G L) (x : V) : (col (rows G L) x).card ≤ P := by
  by_cases h : (col (rows G L) x).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨hx,h'⟩ := mem_side.mp (row_side r.bi (mem_col.mp hy)).2
    rw [col_val r.bi h']
    exact (r.left _ hx h').2
  simp [not_nonempty_iff_eq_empty.mp h]

theorem edges (r : RegularData q P G L) :
    G.edgeSet.ncard ≤ 2*q * (side G (fun z => ¬L z)).card :=
  order_right r.bi (fun i hi h => (r.right i hi h).2)

theorem sizes (r : RegularData q P G L) :
    P * (side G L).card ≤ q^5 * (side G (fun z => ¬L z)).card := by
  have hh (v) (hv : v ∈ side G L) := (r.left v (mem_side.mp hv).1 (mem_side.mp hv).2).1
  have he := sum_le_sum hh
  rw [←mul_sum,sum_const,smul_eq_mul,Nat.mul_comm] at he
  refine he.trans ((Nat.mul_le_mul_left _ (val_total_le _ _)).trans ?_)
  have hq := r.large
  have h₂ := Nat.mul_le_mul_left (2048*q^2*2) r.edges
  have h₃ := Nat.mul_le_mul_right (q^3*(side G (fun z => ¬L z)).card)
    (by nlinarith : 8192 ≤ q^2)
  linarith only [h₂,h₃]

theorem dominates (r : RegularData q P G L) {x : V} (h : x ∈ side G L) :
    q^40 < val G x := by
  have hq := r.large
  have h₁ := (r.left x (mem_side.mp h).1 (mem_side.mp h).2).1
  have h₂ := (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 43 ≤ 209)).trans r.ample
  have h₃ := Nat.mul_lt_mul_of_pos_right (by omega : 2048 < q)
    (by positivity : 0 < q^42)
  apply Nat.lt_of_mul_lt_mul_left (a := 2048*q^2)
  linarith only [h₁,h₂,h₃]

end RegularData

def clusters (G : SimpleGraph V) (L : V → Prop) (q P : ℕ) :=
  sel (side G (fun z => ¬L z)) (fun y =>
    ∃ x ∈ rows G L y, q/16384 ≤ (rows G L y ∩ ball (rows G L) (q^30) P x).card)

theorem sparse_clusters [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} {L : V → Prop}
    {q P : ℕ} (r : RegularData q P G L) (hs : q^267 ≤ 2^(q/16384))
    (hf : Hosts F G) (he : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard) :
    16 * (clusters G L q P).card ≤ 7 * (side G (fun z => ¬L z)).card := by
  let S := side G (fun z => ¬L z)
  let C := clusters G L q P
  let R := rows G L
  let B := strip F (q^40) (q^40*P)
  by_cases h : C.Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨x,hx,_⟩ := (mem_sel.mp hy).2
    let Good (y : V) (z : ↥(side G L)) := y ∈ C →
        z.val ∈ R y ∧ q/16384 ≤ (R y ∩ ball R (q^30) P z.val).card
    have hex (y : V) : ∃ z : ↥(side G L), Good y z := by
      by_cases h : y ∈ C
      · obtain ⟨v,hv,hv'⟩ := (mem_sel.mp h).2
        exact ⟨⟨v,(row_side r.bi hv).2⟩,fun _ => ⟨hv,hv'⟩⟩
      exact ⟨⟨x,(row_side r.bi hx).2⟩,fun h' => (h h').elim⟩
    choose c hc using hex
    have hz : P * Fintype.card ↥(side G L) ≤ q^5 * S.card := by
      rw [Fintype.card_coe]
      exact r.sizes
    have hq := r.large
    obtain ⟨paint,hpaint⟩ := dictionary_trim R B S c Subtype.val (by omega) r.ample hs
      r.row r.column (strip_row _ _ _) (strip_col _ _ _) hz (fun _ _ h => (row_side r.bi h).1)
    obtain ⟨f,b,hb⟩ := paint_case hf (q^40) paint
    obtain ⟨A,_,ha,hA⟩ := clip F f f.injective R S (D := q^40) r.column
    have hx {i j : V} (h : i ∈ R j) : q^40 < val F (f i) := by
      refine (r.dominates (row_side r.bi h).2).trans_le ?_
      rw [val_eq,val_eq]
      exact f.degree_le i
    have hd : q^40 * (S \ A).card ≤ 8*q^3*S.card := by
      have hh := Nat.mul_le_mul_left (q^2) r.edges
      change q^2 * G.edgeSet.ncard ≤ q^2 * (2*q*S.card) at hh
      linarith only [ha,hh,he]
    exact hpaint f f f.injective f.injective A
      (fun j hj i hi => mem_strip.mpr ⟨f.toHom.map_adj (mem_rows.mp hi).2,
        (hA j hj).1,hx hi,(hA j hj).2 i hi⟩) hd
      (fun j hj => ⟨b,fun i hi => hb (mem_rows.mp hi).2.symm (hx hi) (hA j hj).1⟩)
      C (fun _ h => (mem_sel.mp h).1) hc
  change 16 * C.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp h]

section Spectrum
variable {X : Type}

theorem small_spectrum (w : X → ℕ) (P k j d : ℕ) (hd : 0 < d)
    (T : Finset X) (ht : ∀ x ∈ T, d * w x < P)
    (h : ∀ l, ∀ U ⊆ T, (∀ x ∈ U, P ≤ 2^(l+1)*d*w x) → U.card ≤ (j+l+1)*k) :
    d * (∑ x ∈ T, w x) ≤ 2*(j+2)*k*P := by
  by_cases h₀ : P ≤ d
  · have hh : ∑ x ∈ T, w x = 0 := by
      refine sum_eq_zero ?_
      intro x hx
      by_contra! h'
      have hi := Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr h')
      rw [mul_one] at hi
      have := ht x hx
      omega
    simp [hh]
  let U := T.filter (fun x => P ≤ 2*d*w x)
  let A := T \ U
  have hu : U ⊆ T := filter_subset _ _
  have ha : A ⊆ T := sdiff_subset
  have hc : U.card ≤ (j+1)*k := by
    simpa using h 0 U hu (fun x hx => by simpa using (mem_filter.mp hx).2)
  have he : d * (∑ x ∈ U, w x) ≤ (j+1)*k*P := by
    rw [mul_sum]
    refine (sum_le_sum (fun x hx => (ht x (hu hx)).le)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  have hA (x) (hx : x ∈ A) : 2*d*w x < P := by
    obtain ⟨hxt,hx'⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge (fun hh => hx' (mem_filter.mpr ⟨hxt,hh⟩))
  have ih := small_spectrum w P k (j+1) (2*d) (by omega) A hA (by
    intro l V hv hh
    have := h (l+1) V (hv.trans ha) (by
      intro x hx
      rw [pow_succ 2 (l+1),mul_assoc _ 2 d]
      exact hh x hx)
    rwa [show j+1+l+1 = j+(l+1)+1 by omega])
  rw [←sum_sdiff hu]
  change d * ((∑ x ∈ A, w x) + _) ≤ _
  linarith only [he,ih]
termination_by P-d
decreasing_by omega

theorem spectrum (w : X → ℕ) (P k d : ℕ) (hd : 0 < d)
    (T : Finset X) (ht : ∀ x ∈ T, d * w x < P)
    (h : 4*k*P < d * (∑ x ∈ T, w x)) :
    ∃ l, ∃ U ⊆ T, (∀ x ∈ U, P ≤ 2^(l+1)*d*w x) ∧ (l+1)*k < U.card := by
  by_contra! h'
  exact not_lt_of_ge (small_spectrum w P k 0 d hd T ht
    (fun l U hu hf => by simpa using h' l U hu hf)) h

end Spectrum

theorem many_pairs {G : SimpleGraph V} {L : V → Prop}
    {q P : ℕ} (r : RegularData q P G L) (hg : 0 < G.edgeSet.ncard)
    (h : 16 * (clusters G L q P).card ≤ 7 * (side G (fun z => ¬L z)).card) :
    ∃ j : ℕ, ∃ E ⊆ (side G L) ×ˢ (side G L),
      (∀ e ∈ E, P ≤ 2^(j+1)*q^30*(common (rows G L) e.1 e.2).card) ∧
        (j+1)*(q^12*(side G L).card) < E.card := by
  let R := rows G L
  let Z := side G L
  let S := side G (fun z => ¬L z)
  let C := clusters G L q P
  let w (e : V × V) := (common R e.1 e.2).card
  let T := sel (Z ×ˢ Z) (fun e => q^30 * w e < P)
  have hc : S \ C ⊆ T.biUnion (fun e => common R e.1 e.2) := by
    intro y hy
    obtain ⟨hy,hc⟩ := mem_sdiff.mp hy
    obtain ⟨hy',hny⟩ := mem_side.mp hy
    have hq := r.large
    have hl := (r.right y hy' hny).1
    have hv : (R y).card = val G y := rows_val hny
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (R y).card)
    have hsmall : (R y ∩ ball R (q^30) P x).card < q/16384 :=
      lt_of_not_ge (fun hh => hc (mem_sel.mpr ⟨hy,x,hx,hh⟩))
    have hex : ∃ v ∈ R y, v ∉ ball R (q^30) P x := by
      by_contra! h'
      rw [inter_eq_left.mpr h'] at hsmall
      omega
    obtain ⟨v,hv,hv'⟩ := hex
    have ht : (x,v) ∈ T := mem_sel.mpr
      ⟨mem_product.mpr ⟨(row_side r.bi hx).2,(row_side r.bi hv).2⟩,
       lt_of_not_ge (fun h => hv' (mem_ball.mpr h))⟩
    exact mem_biUnion.mpr ⟨(x,v),ht,mem_common.mpr ⟨hx,hv⟩⟩
  have hw : (S \ C).card ≤ ∑ e ∈ T, w e := (card_le_card hc).trans card_biUnion_le
  have hcard : S.card ≤ 2 * ∑ e ∈ T, w e := by
    have := le_card_sdiff C S
    change 16*C.card ≤ 7*S.card at h
    omega
  have hq := r.large
  have hq' : 0 < q := by omega
  have hs : 0 < S.card := by
    have hh : G.edgeSet.ncard ≤ 2*q*S.card := r.edges
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at hh
    omega
  have hn : 4*(q^12*Z.card)*P < q^30*(∑ e ∈ T, w e) := by
    have h₀ := Nat.mul_le_mul_left (4*q^12)
      (show P*Z.card ≤ q^5*S.card from r.sizes)
    have h₁ := Nat.mul_le_mul_left (q^30) hcard
    have h₂ : 8*q^17 < q^30 := by
      refine (Nat.mul_lt_mul_of_pos_right (by omega : 8 < q) (pow_pos hq' _)).trans_le ?_
      rw [←pow_succ']
      exact Nat.pow_le_pow_right hq' (by decide)
    have h₃ := Nat.mul_lt_mul_of_pos_right h₂ hs
    linarith only [h₀,h₁,h₃]
  obtain ⟨j,E,hE,he,h'⟩ := spectrum w P _ _ (pow_pos hq' _) T
    (fun _ hx => (mem_sel.mp hx).2) hn
  exact ⟨j,E,fun _ hx => (mem_sel.mp (hE hx)).1,he,h'⟩

/- Encode connected sets by growth from one vertex. A sparse family of
marks on vertex pairs then handles the complement of the dictionary case. -/
section LinkedSets
variable {X Y : Type} [DecidableEq X]

def joinPair (E : Finset (X × X)) (i j : X) := (i,j) ∈ E ∨ (j,i) ∈ E
def insidePairs (E : Finset (X × X)) (S : Finset X) := E ∩ (S ×ˢ S)

def linked (E : Finset (X × X)) (S : Finset X) : Prop :=
  ∀ P : Finset X → Prop, (∀ i, P {i}) →
    (∀ T i j, i ∈ T → j ∉ T → joinPair E i j → P T → P (insert j T)) → P S

theorem linked_nonempty {E : Finset (X × X)} {S : Finset X} (h : linked E S) :
    S.Nonempty :=
  h Finset.Nonempty (fun _ => singleton_nonempty _) (fun _ _ _ _ _ _ _ => insert_nonempty _ _)

theorem maximal_link (E : Finset (X × X)) {S : Finset X} (hs : S.Nonempty) :
    ∃ T ⊆ S, linked E T ∧
      ∀ i ∈ T, ∀ j ∈ S, joinPair E i j → j ∈ T := by
  let A := sel S.powerset (linked E)
  obtain ⟨i,hi⟩ := hs
  have ha : {i} ∈ A :=
    mem_sel.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),fun _ h _ => h i⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image A Finset.card ⟨_,ha⟩
  obtain ⟨h₀,h₁⟩ := mem_sel.mp ht
  have hsub := mem_powerset.mp h₀
  refine ⟨T,hsub,h₁,?_⟩
  intro u hu v hv he
  by_contra h
  have h₃ : linked E (insert v T) :=
    fun P a b => b T u v hu h he (h₁ P a b)
  have := hm _ (mem_sel.mpr ⟨mem_powerset.mpr (insert_subset hv hsub),h₃⟩)
  rw [card_insert_of_notMem h] at this
  omega

theorem dense_link (E : Finset (X × X)) (S : Finset X) (k : ℕ)
    (h : k*S.card < (insidePairs E S).card) :
    ∃ T ⊆ S, linked E T ∧ k*T.card < (insidePairs E T).card := by
  have hs : S.Nonempty := by
    by_contra! h'
    simp [insidePairs,h'] at h
  obtain ⟨T,ht,h₁,h₂⟩ := maximal_link E hs
  by_cases hh : k*T.card < (insidePairs E T).card
  · exact ⟨T,ht,h₁,hh⟩
  have hsub : insidePairs E S ⊆ insidePairs E T ∪ insidePairs E (S \ T) := by
    intro e he
    obtain ⟨he,hx⟩ := mem_inter.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    by_cases h : e.1 ∈ T
    · exact mem_union_left _ (mem_inter.mpr ⟨he,
        mem_product.mpr ⟨h,h₂ _ h _ hj (Or.inl he)⟩⟩)
    have h' : e.2 ∉ T := fun ht => h (h₂ _ ht _ hi (Or.inr he))
    exact mem_union_right _ (mem_inter.mpr ⟨he,
      mem_product.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩,mem_sdiff.mpr ⟨hj,h'⟩⟩⟩)
  have he := (card_le_card hsub).trans (card_union_le _ _)
  have hc := congrArg (k * ·) (card_sdiff_add_card_eq_card ht)
  rw [mul_add] at hc
  obtain ⟨U,hu,h₃,h₄⟩ := dense_link E (S \ T) k (by omega)
  exact ⟨U,hu.trans sdiff_subset,h₃,h₄⟩
termination_by S.card
decreasing_by
  have := card_pos.mpr (linked_nonempty h₁)
  have := card_sdiff_add_card_eq_card ht
  omega

theorem linked_code {E : Finset (X × X)} {S : Finset X} (hc : linked E S)
    (U : Finset Y) (N : Y → Finset Y) (D : ℕ) (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) :
    ∃ B : Finset (X → Y), B.card ≤ U.card * D^S.card ∧
      ∀ f : X → Y, (∀ i ∈ S, f i ∈ U) →
      (∀ i ∈ S, ∀ j ∈ S, joinPair E i j → f j ∈ N (f i)) →
      ∃ g ∈ B, ∀ i ∈ S, g i = f i := by
  refine hc (fun T => ∃ B : Finset (X → Y), B.card ≤ U.card * D^T.card ∧
      ∀ f : X → Y, (∀ i ∈ T, f i ∈ U) →
      (∀ i ∈ T, ∀ j ∈ T, joinPair E i j → f j ∈ N (f i)) →
      ∃ g ∈ B, ∀ i ∈ T, g i = f i) ?_ ?_
  · intro x
    refine ⟨U.image (fun y _ => y),card_image_le.trans (Nat.le_mul_of_pos_right _ (pow_pos hd _)),?_⟩
    intro f hf _
    exact ⟨fun _ => f x,mem_image.mpr ⟨f x,hf x (mem_singleton_self _),rfl⟩,
      by intro i hi; rw [mem_singleton.mp hi]⟩
  · intro T i j hi hj he ih
    obtain ⟨B,hb,hb'⟩ := ih
    let A (g : X → Y) := (N (g i)).image (fun y => Function.update g j y)
    refine ⟨B.biUnion A,?_,?_⟩
    · have h (g : X → Y) : (A g).card ≤ D := card_image_le.trans (hn _)
      refine card_biUnion_le.trans ((sum_le_sum (fun g _ => h g)).trans ?_)
      rw [sum_const,smul_eq_mul,card_insert_of_notMem hj,pow_succ,←mul_assoc]
      exact Nat.mul_le_mul_right _ hb
    · intro f hf ha
      obtain ⟨g,hg,hg'⟩ := hb' f (fun x hx => hf x (mem_insert_of_mem hx))
        (fun x hx y hy => ha x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      have hh : f j ∈ N (g i) := by
        rw [hg' i hi]
        exact ha i (mem_insert_of_mem hi) j (mem_insert_self _ _) he
      refine ⟨Function.update g j (f j),mem_biUnion.mpr
        ⟨g,hg,mem_image.mpr ⟨f j,hh,rfl⟩⟩,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp
      · have h : x ≠ j := by rintro rfl; contradiction
        rw [Function.update_of_ne h,hg' x hx]

end LinkedSets

section Hits
variable {X I : Type} [Fintype X] [DecidableEq X]

theorem bin_step (a k : ℕ) : a^(k+1)+(k+1)*a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [←pow_succ] at h
    refine le_trans ?_ h
    rw [pow_succ a (k+1),pow_succ a k]
    have hn := Nat.zero_le ((k+1)*a^k)
    linarith only [hn]

theorem bin_half {n : ℕ} (h : 0 < n) :
    2 * (n-1)^n ≤ n^n := by
  cases n with
  | zero => contradiction
  | succ a =>
    simp only [Nat.succ_sub_one]
    refine le_trans ?_ (bin_step a a)
    rw [pow_succ]
    linarith only [Nat.zero_le (a^a)]

theorem count_avoid {n d : ℕ} (i : Fin n) (S : Finset X) (h : n*d ≤ S.card) :
    2^d * count (fun f : X → Fin n => ∀ x ∈ S, f x ≠ i) ≤ Fintype.card (X → Fin n) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he : count (fun j => j ≠ i) = n-1 := by
    have hh : hits (fun j => j ≠ i) = univ.erase i := by ext; simp [hit_mem]
    rw [count,hh,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq h
  have hm := count_restrict (fun j => j ≠ i) T
  rw [he,Fintype.card_fin,ht'] at hm
  have hh := count_le (P := fun f : X → Fin n => ∀ x ∈ S, f x ≠ i)
    (Q := fun f => ∀ x ∈ T, f x ≠ i) (fun _ hf x hx => hf x (ht hx))
  refine (Nat.mul_le_mul_left _ (hh.trans hm)).trans ?_
  rw [←mul_assoc,pow_mul,←mul_pow,Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bin_half hn) d)).trans_eq ?_
  rw [←pow_mul,←pow_add,Nat.add_sub_of_le (h.trans (card_le_univ S))]

theorem count_one {n : ℕ} (i : Fin n) (x : X) :
    n * count (fun f : X → Fin n => f x = i) ≤ Fintype.card (X → Fin n) := by
  have he : count (fun j => j = i) = 1 := by
    have hh : hits (fun j => j = i) = {i} := by ext; simp [hit_mem]
    rw [count,hh,card_singleton]
  have h := count_restrict (fun j => j = i) ({x} : Finset X)
  rw [he,Fintype.card_fin,card_singleton,one_pow,one_mul] at h
  have hh := count_le (P := fun f : X → Fin n => f x = i)
    (Q := fun f => ∀ y ∈ ({x} : Finset X), f y = i) (fun f hf y hy =>
      by rw [mem_singleton.mp hy]; exact hf)
  refine (Nat.mul_le_mul_left _ (hh.trans h)).trans_eq ?_
  have : Nonempty X := ⟨x⟩
  rw [←pow_succ',Nat.sub_add_cancel Fintype.card_pos,Fintype.card_fun,Fintype.card_fin]

theorem test_cost {Ω : Type} [Fintype Ω] (S : Finset I) (w : I → ℕ) (Q : Ω → I → Prop)
    (n : ℕ) (h : ∀ i ∈ S, n * count (fun f => Q f i) ≤ Fintype.card Ω) :
    n * (∑ f, ∑ i ∈ sel S (Q f), w i) ≤ Fintype.card Ω * ∑ i ∈ S, w i := by
  simp only [sel,sum_filter]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [←sum_filter,sum_const,smul_eq_mul,←mul_assoc]
  exact Nat.mul_le_mul_right _ (h i hi)

theorem draw_two {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (M A : Ω → ℕ) (n k w h : ℕ)
    (hm : n * ∑ f, M f ≤ Fintype.card Ω * w)
    (ha : k * ∑ f, A f ≤ Fintype.card Ω * h) :
    ∃ f, n*k*(M f + A f) ≤ k*w + n*h := by
  by_contra! h
  have h₀ := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun f _ => h f)
  rw [sum_const,card_univ,smul_eq_mul,←mul_sum,sum_add_distrib] at h₀
  have h₁ := Nat.mul_le_mul_left k hm
  have h₂ := Nat.mul_le_mul_left n ha
  linarith only [h₀,h₁,h₂]

omit [Fintype X] in
theorem patch {H : ℕ} (T : I → Finset X) (A : Finset I)
    (h : ∀ b ∈ A, (T b).Nonempty) (w : X → ℕ) (hw : ∀ x, w x ≤ H) :
    ∃ J : Finset X, (∀ b ∈ A, ∃ x ∈ T b, x ∈ J) ∧ (∑ x ∈ J, w x) ≤ ∑ _b ∈ A, H := by
  have pick (b : ↥A) : ∃ x, x ∈ T b.val := h _ b.property
  choose p hp using pick
  refine ⟨univ.image p,fun b hb => ⟨_,hp ⟨b,hb⟩,mem_image_of_mem p (mem_univ _)⟩,?_⟩
  refine (sum_le_sum (fun x _ => hw x)).trans ?_
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_image_le.trans_eq (by rw [card_univ,Fintype.card_coe]))

theorem weighted_mark {n d H : ℕ} (i : Fin n) (B : Finset I) (T : I → Finset X)
    (w : X → ℕ) (hw : ∀ x, w x ≤ H)
    (ht : ∀ b ∈ B, n*d ≤ (T b).card) (hd : 0 < d) :
    ∃ U : Finset X, (∀ b ∈ B, ∃ x ∈ T b, x ∈ U) ∧
      n*2^d * (∑ x ∈ U, w x) ≤ 2^d * (∑ x, w x) + n * (B.card * H) := by
  let M (f : X → Fin n) := sel univ (fun x => f x = i)
  let A (f : X → Fin n) := sel B (fun b => ∀ x ∈ T b, f x ≠ i)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have : Nonempty (Fin n) := ⟨i⟩
  have hm : n * (∑ f, ∑ x ∈ M f, w x) ≤ Fintype.card (X → Fin n) * ∑ x, w x :=
    test_cost (Ω := X → Fin n) univ w (fun f x => f x = i) n (fun x _ => count_one i x)
  have ha : 2^d * (∑ f, ∑ _b ∈ A f, H) ≤ Fintype.card (X → Fin n) * ∑ _b ∈ B, H :=
    test_cost (Ω := X → Fin n) B (fun _ => H) (fun f b => ∀ x ∈ T b, f x ≠ i) (2^d)
      (fun b hb => count_avoid i (T b) (ht b hb))
  rw [sum_const,smul_eq_mul] at ha
  obtain ⟨f,hf⟩ := draw_two (fun f => ∑ x ∈ M f, w x) (fun f => ∑ _b ∈ A f, H) n
    (2^d) (∑ x, w x) (B.card * H) hm ha
  obtain ⟨J,hJ,hJ'⟩ := patch T (A f) (fun b hb => card_pos.mp
    ((Nat.mul_pos hn hd).trans_le (ht _ (mem_sel.mp hb).1))) w hw
  refine ⟨M f ∪ J,?_,?_⟩
  · intro b hb
    by_cases h : ∀ x ∈ T b, f x ≠ i
    · obtain ⟨x,hx,hx'⟩ := hJ b (mem_sel.mpr ⟨hb,h⟩)
      exact ⟨x,hx,mem_union_right _ hx'⟩
    push Not at h
    obtain ⟨x,hx,hx'⟩ := h
    exact ⟨x,hx,mem_union_left _ (mem_sel.mpr ⟨mem_univ _,hx'⟩)⟩
  · refine le_trans (Nat.mul_le_mul_left _ ?_) hf
    have he : (∑ x ∈ M f ∪ J, w x) + (∑ x ∈ M f ∩ J, w x) =
        (∑ x ∈ M f, w x) + ∑ x ∈ J, w x := Finset.sum_union_inter
    exact (Nat.le.intro he).trans (Nat.add_le_add_left hJ' _)

end Hits

section HitLinked
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype Y]

theorem hit_linked {E : Finset (X × X)} {S : Finset X} (hc : linked E S)
    (U : Finset Y) (N : Y → Finset Y) {D n d H : ℕ} (hD : 0 < D)
    (hN : ∀ i, (N i).card ≤ D) (hn : 0 < n) (hd : 0 < d)
    (he : n*d ≤ (insidePairs E S).card)
    (w : Y × Y → ℕ) (hw : ∀ x, w x ≤ H) :
    ∃ B : Finset (Y × Y),
      n * 2^d * (∑ e ∈ B, w e) ≤ 2^d * (∑ e, w e) + n * (U.card * D^S.card * H) ∧
      ∀ f : X → Y, Function.Injective f → (∀ i ∈ S, f i ∈ U) →
      (∀ i ∈ S, ∀ j ∈ S, joinPair E i j → f j ∈ N (f i)) →
      ∃ e ∈ insidePairs E S, (f e.1,f e.2) ∈ B := by
  obtain ⟨A,ha,ha'⟩ := linked_code hc U N D hD hN
  let C := sel A (fun g => Set.InjOn g ↑S)
  let T (g : X → Y) := (insidePairs E S).image (fun e => (g e.1,g e.2))
  have ht (g) (hg : g ∈ C) : n*d ≤ (T g).card := by
    have hi := (mem_sel.mp hg).2
    have hj : Set.InjOn (fun e : X × X => (g e.1,g e.2)) ↑(insidePairs E S) := by
      intro i h₁ j h₂ he
      obtain ⟨hi₁,hi₂⟩ := mem_product.mp (mem_inter.mp h₁).2
      obtain ⟨hj₁,hj₂⟩ := mem_product.mp (mem_inter.mp h₂).2
      exact Prod.ext (hi hi₁ hj₁ (congrArg Prod.fst he)) (hi hi₂ hj₂ (congrArg Prod.snd he))
    exact he.trans_eq (card_image_of_injOn hj).symm
  obtain ⟨B,hb,hb'⟩ := weighted_mark (⟨0,hn⟩ : Fin n) C T w hw ht hd
  refine ⟨B,hb'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ((card_le_card (show C ⊆ A from fun _ h => (mem_sel.mp h).1)).trans ha))) _),?_⟩
  intro f hf hs hr
  obtain ⟨g,hg,hg'⟩ := ha' f hs hr
  have hgc : g ∈ C := by
    refine mem_sel.mpr ⟨hg,?_⟩
    intro x hx y hy he
    exact hf ((hg' _ hx).symm.trans (he.trans (hg' _ hy)))
  obtain ⟨e,he,hb⟩ := hb g hgc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_inter.mp hi).2
  rw [hg' _ h₁,hg' _ h₂] at hb
  exact ⟨i,hi,hb⟩
end HitLinked

theorem power_gap {q k : ℕ} (hq : 128 ≤ q) (hk : 0 < k) (j : ℕ) :
    q^20 * (2^(j+1)*q^41)^k ≤ 2^(q^2*(j+1)*k) := by
  have he : q ≤ 2^q := (Nat.lt_two_pow_self).le
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left he 20)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^(j+1)) (Nat.pow_le_pow_left he 41)) k)).trans ?_
  rw [←pow_mul,←pow_mul,←pow_add,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ := Nat.mul_le_mul_left (q*20) hk
  have h₂ : j+1+q*61 ≤ q^2*(j+1) := by
    have := Nat.mul_le_mul_right j (by nlinarith : 1 ≤ q^2)
    nlinarith
  have h₃ := Nat.mul_le_mul_right k h₂
  linarith only [h₁,h₃]

theorem charge_bound {q n k m e t : ℕ} (hq : 128 ≤ q) (hn : 0 < n)
    (hg : q^20 * k ≤ n) (he : e ≤ q^2*m)
    (ht : q^10*n*t ≤ n*(q^4*(2*e)) + q^10*(k*(q^10*(2*e)))) : 16*q*t ≤ m := by
  have h₁ := Nat.mul_le_mul_right (2*e) hg
  have h₂ := Nat.mul_le_mul_right (2*e*n)
    (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 0 ≤ 4))
  rw [pow_zero] at h₂
  have h₃ := Nat.mul_le_mul_left (4*q^4*n) he
  have h₄ := Nat.mul_le_mul_right (q^7*n*m) (by nlinarith : 64 ≤ q)
  have h₅ := Nat.mul_le_mul_right (n*m)
    (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 8 ≤ 10))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos (by omega : 0 < q) 10) hn)
  have h₀ : q^10*n*t ≤ 4*q^6*n*m := by linarith only [ht,h₁,h₂,h₃]
  have h₇ := Nat.mul_le_mul_left (16*q) h₀
  linarith only [h₇,h₄,h₅]

theorem strip_weight (F : SimpleGraph V) (D H : ℕ) :
    (∑ e : V × V, (common (strip F D H) e.1 e.2).card) ≤
      D * (2 * F.edgeSet.ncard) := by
  let R := strip F D H
  rw [Fintype.sum_prod_type]
  have h (x : V) : ∑ z, (common R x z).card ≤ D * val F x := by
    rw [common_sum]
    refine (sum_le_sum (fun y _ => strip_row F D H y)).trans ?_
    have hm : col R x ⊆ F.neighborFinset x := by
      intro y hy
      exact (mem_neighborFinset _ _ _).mpr (mem_strip.mp (mem_col.mp hy)).1.symm
    rw [sum_const,smul_eq_mul,Nat.mul_comm,val_eq,←card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_left _ (card_le_card hm)
  refine (sum_le_sum (fun x _ => h x)).trans_eq ?_
  rw [←mul_sum,total]

theorem tall_count (F : SimpleGraph V) (q P : ℕ) :
    P * (sel univ (fun i => P ≤ q^3*val F i)).card ≤ q^3*(2*F.edgeSet.ncard) := by
  let U := sel univ (fun i => P ≤ q^3*val F i)
  calc
    _ = ∑ _v ∈ U, P := by simp [U,Nat.mul_comm]
    _ ≤ ∑ v ∈ U, q^3*val F v := sum_le_sum (fun i hi => (mem_sel.mp hi).2)
    _ ≤ _ := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ (val_total_le _ _)

theorem weight_cap (F : SimpleGraph V) (D H : ℕ) (e : V × V) :
    (common (strip F D H) e.1 e.2).card ≤ H :=
  (card_le_card (show common (strip F D H) e.1 e.2 ⊆ col (strip F D H) e.1
    from fun _ h => mem_col.mpr (mem_common.mp h).1)).trans (strip_col _ _ _ _)

theorem cheap_marks [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} {L : V → Prop}
    {q P : ℕ} (r : RegularData q P G L) (hg : 0 < G.edgeSet.ncard)
    (h : 16 * (clusters G L q P).card ≤ 7 * (side G (fun z => ¬L z)).card)
    (he : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard) :
    ∃ B : Finset (W × W),
      16*q * (∑ e ∈ B, (common (strip F (q^4) (q^7*P)) e.1 e.2).card) ≤ G.edgeSet.ncard ∧
      ∀ f : V → W, Function.Injective f → (∀ i ∈ side G L, P ≤ q^3*val F (f i)) →
      (∀ y x, x ∈ rows G L y → f x ∈ strip F (q^4) (q^7*P) (f y)) →
      ∃ (y x z : V), x ∈ rows G L y ∧ z ∈ rows G L y ∧ (f x,f z) ∈ B := by
  obtain ⟨j,E,hE,hp,hk⟩ := many_pairs r hg h
  let k := (j+1)*q^12
  have hh : k*(side G L).card < (insidePairs E (side G L)).card := by
    rw [insidePairs,inter_eq_left.mpr hE]
    simpa only [k,mul_assoc] using hk
  obtain ⟨S,hs,hc,hd⟩ := dense_link E _ k hh
  let U := sel univ (fun i => P ≤ q^3*val F i)
  let R := strip F (q^4) (q^7*P)
  let N := ball R (2^(j+1)*q^30) P
  let D := 2^(j+1)*q^41
  let d := q^2*(j+1)*S.card
  let w (e : W × W) := (common R e.1 e.2).card
  have hq := r.large
  have hq' : 0 < q := by omega
  have hp' : 0 < P := (pow_pos hq' _).trans_le r.ample
  have hk' : 0 < S.card := card_pos.mpr (linked_nonempty hc)
  have hn (i) : (N i).card ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hp'
    refine (ball_size R _ _ (strip_row _ _ _) (strip_col _ _ _) _).trans_eq ?_
    unfold D
    ring
  have hnd : q^10*d ≤ (insidePairs E S).card := by
    rw [show q^10*d = k*S.card by unfold d k; ring]
    exact hd.le
  obtain ⟨B,hb,hb'⟩ := hit_linked hc U N (by unfold D; positivity : 0 < D) hn
    (pow_pos hq' 10) (by unfold d; positivity : 0 < d) hnd w (weight_cap F _ _)
  refine ⟨B,?_,?_⟩
  · have h₀ : U.card * D^S.card * (q^7*P) ≤ D^S.card * (q^10*(2*F.edgeSet.ncard)) := by
      have hh := Nat.mul_le_mul_left (D^S.card * q^7)
        (show P * U.card ≤ q^3*(2*F.edgeSet.ncard) from tall_count F q P)
      linarith only [hh]
    have h₁ : ∑ e, w e ≤ q^4*(2*F.edgeSet.ncard) := strip_weight F _ _
    exact charge_bound (by omega : 128 ≤ q) (by positivity : 0 < 2^d)
      (power_gap (by omega) hk' j) he
      (hb.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₀)))
  · intro f hf hu hm
    have hc' {x z} (hx : (x,z) ∈ E) : f z ∈ N (f x) := by
      have hsub : (common (rows G L) x z).image f ⊆ common R (f x) (f z) := by
        intro i hi
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
        exact mem_common.mpr ⟨hm y x (mem_common.mp hy).1,hm y z (mem_common.mp hy).2⟩
      have ht := card_le_card hsub
      rw [card_image_of_injective _ hf] at ht
      exact mem_ball.mpr ((hp (x,z) hx).trans (Nat.mul_le_mul_left _ ht))
    obtain ⟨e,he,hb⟩ := hb' f hf (fun i hi => mem_sel.mpr ⟨mem_univ _,hu i (hs hi)⟩)
      (fun _ _ _ _ h => h.elim hc' (fun h => ball_symm _ _ _ (hc' h)))
    have hh := hp e (mem_inter.mp he).1
    have ht : 0 < (common (rows G L) e.1 e.2).card := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
      omega
    obtain ⟨y,hy⟩ := card_pos.mp ht
    exact ⟨y,e.1,e.2,(mem_common.mp hy).1,(mem_common.mp hy).2,hb⟩

theorem can_paint [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} {L : V → Prop}
    {q P : ℕ} (r : RegularData q P G L) (hg : 0 < G.edgeSet.ncard)
    (hf : Hosts F G) (he : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard)
    (Y : Finset W) (hy : 16*q*Y.card ≤ G.edgeSet.ncard) :
    ∃ f : G.Copy F,
      (∀ y x, x ∈ rows G L y → f x ∈ strip F (q^4) (q^7*P) (f y)) ∧
      (∀ y ∈ side G (fun z => ¬L z), f y ∉ Y) := by
  let S := side G (fun z => ¬L z)
  let paint (i j : W) := decide (val F i ≤ q^7*P ∧ j ∉ Y)
  let H := paintG F (q^4) paint
  have hh : H ≤ F := fun _ _ h => h.1
  have hq := r.large
  have hq' : 0 < q := by omega
  have big (f : G.Copy F) {i j : V} (h : i ∈ rows G L j) : q^4 < val F (f i) := by
    refine ((Nat.pow_le_pow_right hq' (by decide : 4 ≤ 40)).trans_lt
      (r.dominates (row_side r.bi h).2)).trans_le ?_
    rw [val_eq,val_eq]
    exact f.degree_le i
  have exists_row (y : V) (hy : y ∈ S) : (rows G L y).Nonempty := by
    obtain ⟨hy,hny⟩ := mem_side.mp hy
    obtain ⟨x,hx⟩ := (mem_support _).mp hy
    exact ⟨x,mem_rows.mpr ⟨hny,hx⟩⟩
  rcases hf H hh with ⟨⟨g⟩⟩|⟨⟨g⟩⟩
  · let f := (SimpleGraph.Copy.ofLE H F hh).comp g
    have rr (y x : V) (h : x ∈ rows G L y) :
        f x ∈ strip F (q^4) (q^7*P) (f y) ∧ f y ∉ Y := by
      have hx : q^4 < val F (g x) := big f h
      have hu := g.toHom.map_adj (mem_rows.mp h).2.symm
      rcases hu.2 with ⟨_,hy,he⟩ | he
      · have hb : val F (g x) ≤ q^7*P ∧ g y ∉ Y := of_decide_eq_true he
        exact ⟨mem_strip.mpr ⟨hu.1.symm,hy,hx,hb.1⟩,hb.2⟩
      exact (not_le_of_gt hx he.2.1).elim
    refine ⟨f,fun y x h => (rr y x h).1,fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := exists_row y hy
    exact (rr y x hx).2
  · let f := (SimpleGraph.Copy.ofLE (F \ H) F sdiff_le).comp g
    obtain ⟨A,ha,hA,ha'⟩ := clip F f f.injective (rows G L) S (D := q^4) r.column
    have sub : A.image f ⊆ Y := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨x,hx⟩ := exists_row y (ha hy)
      obtain ⟨he,h'⟩ := (sdiff_adj _ _ _ _).mp (g.toHom.map_adj (mem_rows.mp hx).2.symm)
      by_contra hb
      have hcap : val F (g x) ≤ q^7*P :=
        ((ha' y hy).2 x hx).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq' (by decide)))
      have hp : paint (g x) (g y) = true := decide_eq_true ⟨hcap,hb⟩
      exact h' ⟨he,Or.inl ⟨big f hx,(ha' y hy).1,hp⟩⟩
    have hm := card_le_card sub
    have hfi : Function.Injective (⇑f) := f.injective
    rw [card_image_of_injective _ hfi] at hm
    have h₀ : G.edgeSet.ncard ≤ 2*q*S.card := r.edges
    have h₁ := Nat.mul_le_mul_left (q^2) h₀
    have h₂ := Nat.mul_le_mul_right (S \ A).card
      (Nat.mul_le_mul_right (q^3) (by omega : 16 ≤ q))
    have h₃ := congrArg (q^3 * ·) (card_sdiff_add_card_eq_card ha)
    have h₄ := Nat.mul_le_mul_left (q^2) hy
    have h₅ := Nat.mul_le_mul_left (q^3) hm
    have h₆ := Nat.mul_pos (pow_pos hq' 2) hg
    exfalso
    linarith only [he,hA,h₁,h₂,h₃,h₄,h₅,h₆]

theorem normal_lower [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} {L : V → Prop}
    {q P : ℕ} (r : RegularData q P G L) (hs : q^267 ≤ 2^(q/16384))
    (hf : Hosts F G) (hg : 0 < G.edgeSet.ncard) : q^2 * G.edgeSet.ncard < F.edgeSet.ncard := by
  by_contra! h
  obtain ⟨B,hb,hb'⟩ := cheap_marks r hg (sparse_clusters r hs hf h) h
  let R := strip F (q^4) (q^7*P)
  let Y := B.biUnion (fun e => common R e.1 e.2)
  have hy : 16*q*Y.card ≤ G.edgeSet.ncard := (Nat.mul_le_mul_left _
    (show Y.card ≤ ∑ e ∈ B, (common R e.1 e.2).card from card_biUnion_le)).trans hb
  obtain ⟨f,hm,hf'⟩ := can_paint r hg hf h Y hy
  have high (i : V) (hi : i ∈ side G L) : P ≤ q^3*val F (f i) := by
    have hc : val G i ≤ val F (f i) := by rw [val_eq,val_eq]; exact f.degree_le i
    have hq := r.large
    refine (r.left i (mem_side.mp hi).1 (mem_side.mp hi).2).1.trans (Nat.mul_le_mul ?_ hc)
    exact (Nat.mul_le_mul_right _ (by omega : 2048 ≤ q)).trans_eq (by ring)
  obtain ⟨y,x,z,hx,hz,he⟩ := hb' f f.injective high hm
  exact hf' y (row_side r.bi hx).1 (mem_biUnion.mpr
    ⟨(f x,f z),he,mem_common.mpr ⟨hm y x hx,hm y z hz⟩⟩)

theorem normalized : BandBound (@Regular) := by
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.1 (pow_slow 267 16384 (by decide))
  refine ⟨max 16384 (max N M),?_⟩
  intro q hq n m G F h hf
  obtain ⟨P,hp,L,bi,hl,hr⟩ := h
  by_cases hg : 0 < G.edgeSet.ncard
  · have r : RegularData q P G L := ⟨by omega,hp,bi,hl,hr⟩
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right q (by omega : M ≤ q)).trans_eq
      (pow_two _).symm)).trans (normal_lower r (hN q (by omega)) hf hg).le
  simp [Nat.eq_zero_of_not_pos hg]

/- End of the high-degree case. The rest of the proof treats the low band. -/
theorem high_done : BandBound (@High) := regular_to_high normalized

def arcs (G : SimpleGraph V) := sel univ (fun e : V × V => G.Adj e.1 e.2)
def part (G : SimpleGraph V) (S : Finset V) := insidePairs (arcs G) S
theorem mem_part {G : SimpleGraph V} {S : Finset V} {e : V × V} :
    e ∈ part G S ↔ G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [part,insidePairs,arcs,mem_sel]
theorem join_arcs {G : SimpleGraph V} {u v : V} :
    joinPair (arcs G) u v ↔ G.Adj u v := by
  simp [joinPair,arcs,mem_sel,adj_comm (G := G) v u]

def minimalPart (G : SimpleGraph V) (s : ℕ) (S : Finset V) : Prop :=
  s*S.card < (part G S).card ∧ ∀ T ⊂ S, (part G T).card ≤ s*T.card

theorem minimalPart_link {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (h : minimalPart G s S) : linked (arcs G) S := by
  obtain ⟨T,ht,hc,h'⟩ := dense_link (arcs G) S s h.1
  have he : T = S := eq_of_subset_of_not_ssubset ht
    (fun hs => not_lt_of_ge (h.2 T hs) h')
  rwa [←he]

theorem minimalPart_size {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (h : minimalPart G s S) : s < S.card := by
  have hh : part G S ⊆ S ×ˢ S := fun _ h => mem_product.mpr (mem_part.mp h).2
  have he := h.1.trans_le (card_le_card hh)
  rw [card_product] at he
  exact Nat.lt_of_mul_lt_mul_right he

theorem minimalPart_support {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (h : minimalPart G s S) : S ⊆ active G := by
  intro i hi
  by_contra hn
  have he : part G S ⊆ part G (S.erase i) := by
    intro e he
    obtain ⟨ha,hv,hu⟩ := mem_part.mp he
    have h₁ : e.1 ≠ i := fun hi => hn (hi ▸ mem_active.mpr ((mem_support _).mpr ⟨_,ha⟩))
    have h₂ : e.2 ≠ i := fun hi => hn (hi ▸ mem_active.mpr ((mem_support _).mpr ⟨_,ha.symm⟩))
    exact mem_part.mpr ⟨ha,mem_erase.mpr ⟨h₁,hv⟩,mem_erase.mpr ⟨h₂,hu⟩⟩
  exact not_lt_of_ge ((card_le_card he).trans ((h.2 _ (erase_ssubset hi)).trans
    (Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))))) h.1

theorem minimalPart_exists {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (h : s*S.card < (part G S).card) : ∃ T ⊆ S, minimalPart G s T := by
  let A := sel S.powerset (fun T => s*T.card < (part G T).card)
  have he : S ∈ A := mem_sel.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image A Finset.card ⟨S,he⟩
  obtain ⟨hs,h'⟩ := mem_sel.mp ht
  have hsub := mem_powerset.mp hs
  refine ⟨T,hsub,h',?_⟩
  intro U hu
  by_contra! h
  exact not_le_of_gt (card_lt_card hu) (hm _ (mem_sel.mpr
    ⟨mem_powerset.mpr (hu.1.trans hsub),h⟩))

def disjointFamily (A : Finset (Finset V)) := ∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T
def boundedFamily (G : SimpleGraph V) (s K : ℕ) (A : Finset (Finset V)) :=
  disjointFamily A ∧ ∀ T ∈ A, T.card ≤ K ∧ minimalPart G s T

theorem best_family (G : SimpleGraph V) (s K : ℕ) :
    ∃ A : Finset (Finset V), boundedFamily G s K A ∧
      ∀ S : Finset V, S.card ≤ K → (∀ T ∈ A, Disjoint S T) → (part G S).card ≤ s*S.card := by
  let B := sel univ (boundedFamily G s K)
  have he : ∅ ∈ B := mem_sel.mpr ⟨mem_univ _,by simp [boundedFamily,disjointFamily]⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image B Finset.card ⟨_,he⟩
  have hh := (mem_sel.mp ha).2
  refine ⟨A,hh,?_⟩
  intro S hs hd
  by_contra! h
  obtain ⟨T,ht,h'⟩ := minimalPart_exists h
  have hD (U) (hu : U ∈ A) := Disjoint.mono_left ht (hd U hu)
  have hne : T ∉ A := by
    intro he
    have ht := disjoint_self.mp (hD T he)
    have hh := minimalPart_size h'
    simp [ht] at hh
  have he : insert T A ∈ B := by
    refine mem_sel.mpr ⟨mem_univ _,?_,?_⟩
    · intro U hu W hw hne
      rcases mem_insert.mp hu with he|hu' <;> rcases mem_insert.mp hw with hf|hw'
      · exact False.elim (hne (he.trans hf.symm))
      · rw [he]; exact hD W hw'
      · rw [hf]; exact (hD U hu').symm
      exact hh.1 U hu' W hw' hne
    · intro U hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨(card_le_card ht).trans hs,h'⟩
      exact hh.2 U hu
  have := hm _ he
  rw [card_insert_of_notMem hne] at this
  omega

section Grow
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def growth (U : Finset Y) (N : Y → Finset Y) : ℕ → Finset (Finset Y)
  | 0 => ∅
  | 1 => U.image (fun i => {i})
  | t+2 => (growth U N (t+1)).biUnion fun T =>
      (T.biUnion N).image (fun y => insert y T)

theorem growth_size (U : Finset Y) (N : Y → Finset Y) (t : ℕ) :
    ∀ T ∈ growth U N t, T.card ≤ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => simp [growth]
    | 1 => simp [growth]
    | t+2 =>
      intro T ht
      rw [growth] at ht
      obtain ⟨S,hs,h⟩ := mem_biUnion.mp ht
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (t+1) (by omega) _ hs))

theorem growth_bound (U : Finset Y) (N : Y → Finset Y) (D K : ℕ) 
    (hn : ∀ i, (N i).card ≤ D) (hd : 0 < D) (t : ℕ) (ht : t ≤ K) :
    (growth U N t).card ≤ U.card*(K*D)^t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => simp [growth]
    | 1 =>
      rw [growth,pow_one]
      exact card_image_le.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos ht hd))
    | t+2 =>
      rw [growth]
      refine card_biUnion_le.trans ?_
      have hb (S) (hs : S ∈ growth U N (t+1)) :
          ((S.biUnion N).image (fun i => insert i S)).card ≤ K*D := by
        refine card_image_le.trans (card_biUnion_le.trans ((sum_le_sum (fun i _ => hn i)).trans ?_))
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((growth_size U N (t+1) _ hs).trans (by omega))
      refine (sum_le_sum hb).trans ?_
      rw [sum_const,smul_eq_mul,pow_succ,← mul_assoc U.card]
      exact Nat.mul_le_mul_right _ (ih (t+1) (by omega) (by omega))

theorem growth_mem {E : Finset (X × X)} {S : Finset X} (hl : linked E S)
    (U : Finset Y) (N : Y → Finset Y) (f : X → Y) 
    (hu : ∀ i ∈ S, f i ∈ U) (hn : ∀ i ∈ S, ∀ j ∈ S, joinPair E i j → f j ∈ N (f i)) :
    S.image f ∈ growth U N S.card := by
  revert hu hn
  refine hl (fun T => (∀ i ∈ T, f i ∈ U) → (∀ i ∈ T, ∀ j ∈ T, joinPair E i j → f j ∈ N (f i)) →
      T.image f ∈ growth U N T.card) ?_ ?_
  · intro i hu _
    rw [card_singleton,growth,image_singleton]
    exact mem_image_of_mem _ (hu _ (mem_singleton_self _))
  intro T i j hi hj he ih hu hn
  have hh := ih (fun x hx => hu x (mem_insert_of_mem hx))
    (fun x hx y hy => hn x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
  rw [card_insert_of_notMem hj,image_insert]
  have hpos := card_pos.mpr (show T.Nonempty from ⟨_,hi⟩)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [ht] at hh ⊢
  rw [growth]
  exact mem_biUnion.mpr ⟨T.image f,hh,mem_image.mpr
    ⟨f j,mem_biUnion.mpr ⟨f i,mem_image_of_mem _ hi,
      hn i (mem_insert_of_mem hi) j (mem_insert_self _ _) he⟩,rfl⟩⟩

end Grow

section CheapLabels
variable {X Y : Type} [DecidableEq X] [Fintype X]

def repeatTest [DecidableEq Y] (g : X → Y) (S : Finset X) := 8*(S.image g).card ≤ 7*S.card

theorem repeat_bound (S : Finset X) (K A b : ℕ) (hK : S.card ≤ K) 
    (hb : 0 < b) (hA : A*K ≤ b) (hb' : K ≤ b^8) :
    A^S.card * count (fun g : X → Fin (b^8) => repeatTest g S) ≤
      Fintype.card (X → Fin (b^8)) := by
  let r := 7*S.card/8
  let B := b^8
  let T := powersetCard r (univ : Finset (Fin B))
  let Q (U : T) (g : X → Fin B) := ∀ i ∈ S, g i ∈ U.val
  have hr : r ≤ K := by unfold r; omega
  have he : count (fun g : X → Fin B => repeatTest g S) ≤ ∑ U, count (Q U) := by
    refine le_trans (count_le ?_) (count_union Q)
    intro g hg
    unfold repeatTest at hg
    have hh : (S.image g).card ≤ r := by unfold r; omega
    obtain ⟨U,hu,hun,huc⟩ := exists_subsuperset_card_eq (subset_univ _) hh
      (by rw [card_univ,Fintype.card_fin]; exact hr.trans hb')
    exact ⟨⟨U,mem_powersetCard.mpr ⟨hun,huc⟩⟩,fun i hi => hu (mem_image_of_mem _ hi)⟩
  have hh (U : T) : count (Q U) ≤ K^S.card * B^(Fintype.card X - S.card) := by
    have ht := count_restrict (fun i => i ∈ U.val) S
    have he : hits (fun i => i ∈ U.val) = U.val := by ext; simp [hit_mem]
    have hcnt : count (fun i => i ∈ U.val) = U.val.card := congrArg Finset.card he
    rw [hcnt,(mem_powersetCard.mp U.property).2,Fintype.card_fin] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _))
  have ht := sum_le_sum (s := univ) (fun U _ => hh U)
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_coe] at ht
  have hc : T.card ≤ B^r := by
    simp only [T,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  refine (Nat.mul_le_mul_left _ (he.trans (ht.trans (Nat.mul_le_mul_right _ hc)))).trans ?_
  rw [mul_left_comm,←mul_assoc (A^S.card),←mul_pow,←mul_assoc,Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ B^S.card * B^(Fintype.card X - S.card) := by
      apply Nat.mul_le_mul_right
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)).trans ?_
      unfold B
      rw [←pow_mul,←pow_add,←pow_mul]
      exact Nat.pow_le_pow_right hb (by unfold r; omega)
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (card_le_univ S)]

theorem growth_labels (U : Finset X) (N : X → Finset X) (D K b t : ℕ)
    (hn : ∀ i, (N i).card ≤ D) (hd : 0 < D) (ht : t ≤ K) (hp : 0 < t)
    (hb : 0 < b) (hb' : K ≤ b^8) (hb'' : K*D*D*K ≤ b) :
    ∃ g : X → Fin (b^8), D*(sel (growth U N t)
      (fun S => S.card = t ∧ repeatTest g S)).card ≤ U.card := by
  let T := growth U N t
  let P (g : X → Fin (b^8)) (S : Finset X) := S.card = t ∧ repeatTest g S
  have hp' (S : Finset X) (_hs : S ∈ T) :
      (K*D*D)^t * count (fun g => P g S) ≤ Fintype.card (X → Fin (b^8)) := by
    by_cases h : S.card = t
    · have h' := repeat_bound S K (K*D*D) b (h.trans_le ht) hb hb'' hb'
      rw [h] at h'
      exact (Nat.mul_le_mul_left _ (count_le (fun _ hg => hg.2))).trans h'
    · simp [P,h,count,hits]
  have : NeZero (b^8) := ⟨(pow_pos hb _).ne'⟩
  obtain ⟨g,hg⟩ := some_few T P _ hp'
  refine ⟨g,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos (hp.trans_le ht) hd) t)
  rw [←mul_assoc,mul_comm _ U.card]
  have hb₀ := growth_bound U N D K hn hd t ht
  rw [mul_pow (K*D)] at hg
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ 
    (Nat.le_self_pow hp.ne' D))).trans (hg.trans hb₀)

end CheapLabels

section Repeated
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def repeated (S : Finset X) (f : X → Y) := sel S (fun i => ∃ j ∈ S, i ≠ j ∧ f i = f j)

theorem repeated_card (S : Finset X) (f : X → Y) :
    (repeated S f).card ≤ 2*(S.card - (S.image f).card) := by
  obtain ⟨U,hu,hf,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := f) (↑S : Set X) (S.image f) (by simp [Set.SurjOn])
  have hu' : U ⊆ S := hu
  let T := repeated S f
  have hh : (T ∩ U).image f ⊆ (S \ U).image f := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨j,hj,hij,hf'⟩ := (mem_sel.mp hi).2
    exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun hj' => hij (hf hi' hj' hf')⟩,hf'.symm⟩
  have hc := (card_le_card hh).trans card_image_le
  have hinj : Set.InjOn f ↑(T ∩ U : Finset X) := hf.mono (by intro i hi; exact (mem_inter.mp hi).2)
  rw [card_image_of_injOn hinj] at hc
  have hsub : T ⊆ (T ∩ U) ∪ (S \ U) := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sel.mp hi).1,h⟩)
  have hc' := (card_le_card hsub).trans (card_union_le _ _)
  rw [←he,card_image_of_injOn hf,←card_sdiff_of_subset hu']
  exact hc'.trans (by rw [two_mul]; exact Nat.add_le_add_right hc _)

end Repeated

def canonical {Y : Type} [LinearOrder Y] (i j : Y) := (min i j,max i j)

theorem canonical_comm {Y : Type} [LinearOrder Y] (i j : Y) :
    canonical i j = canonical j i := by simp [canonical,min_comm,max_comm]

def colorsOn {Y : Type} [LinearOrder Y] (G : SimpleGraph V) (S : Finset V) (f : V → Y) :=
  (part G S).image (fun e => canonical (f e.1) (f e.2))

theorem colors_lower {Y : Type} [LinearOrder Y] {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (h : minimalPart G s S) (f : V → Y)
    (hrep : 4*(repeated S f).card ≤ S.card)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, G.Adj i j → G.Adj i k → f j = f k → j = k) :
    s*S.card ≤ 4*(colorsOn G S f).card := by
  let T := repeated S f
  let E := part G S \ part G T
  have ht : T ⊆ S := fun _ h => (mem_sel.mp h).1
  have hsmall : T ⊂ S := by
    have := minimalPart_size h
    refine ⟨ht,fun he => ?_⟩
    have hc := card_le_card he
    unfold T at hc
    omega
  let code (e : V × V) := (f e.1,f e.2)
  have he : Set.InjOn code ↑E := by
    intro e ha e' hb h'
    obtain ⟨ha,hno⟩ := mem_sdiff.mp ha
    obtain ⟨h₁,hi,hj⟩ := mem_part.mp ha
    obtain ⟨h₂,hi',hj'⟩ := mem_part.mp (mem_sdiff.mp hb).1
    have he₁ : f e.1 = f e'.1 := congrArg Prod.fst h'
    have he₂ : f e.2 = f e'.2 := congrArg Prod.snd h'
    by_cases hfst : e.1 = e'.1
    · exact Prod.ext hfst (hf _ hi _ hj _ hj' h₁ (hfst.symm ▸ h₂) he₂)
    have hrep₁ : e.1 ∈ T := mem_sel.mpr ⟨hi,e'.1,hi',hfst,he₁⟩
    have hsnd : e.2 = e'.2 := by
      by_contra hn
      exact hno (mem_part.mpr ⟨h₁,hrep₁,mem_sel.mpr ⟨hj,e'.2,hj',hn,he₂⟩⟩)
    exact Prod.ext (hf _ hj _ hi _ hi' h₁.symm (hsnd.symm ▸ h₂.symm) he₁) hsnd
  let B := colorsOn G S f
  have hsub : E.image code ⊆ B ∪ B.image Prod.swap := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    have ha : canonical (f e.1) (f e.2) ∈ B := mem_image_of_mem
      (fun a : V × V => canonical (f a.1) (f a.2)) (mem_sdiff.mp he).1
    rcases le_total (f e.1) (f e.2) with hle|hle
    · exact mem_union_left _ (by simpa only [canonical,min_eq_left hle,max_eq_right hle,code] using ha)
    exact mem_union_right _ (mem_image.mpr
      ⟨_,ha,by simp [canonical,min_eq_right hle,max_eq_left hle,code]⟩)
  have hb := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [card_image_of_injOn he] at hb
  have hh : part G T ⊆ part G S := by
    intro i hi
    obtain ⟨ha,hb,hc⟩ := mem_part.mp hi
    exact mem_part.mpr ⟨ha,ht hb,ht hc⟩
  have hc : E.card + (part G T).card = (part G S).card := card_sdiff_add_card_eq_card hh
  have h₀ := h.2 T hsmall
  have h₃ := Nat.mul_le_mul_left s hrep
  unfold T at h₀ hc
  unfold B at hb
  linarith only [h.1,hb,hc,h₀,h₃,Nat.zero_le (s*S.card)]

/- Local sparsity. Too many disjoint small dense parts permit a palette
obstruction. Removing a maximal family and peeling leaves a sparse target. -/
section Palette
variable {Y : Type} [LinearOrder Y] [Fintype Y]

def paletteFail (G : SimpleGraph V) (S : Finset V) (d : ℕ) (p : Y × Y → Bool) :=
  ∃ g : V → Y, d*S.card ≤ (colorsOn G S g).card ∧
    ∃ c, ∀ e ∈ colorsOn G S g, p e = c

theorem palette_small [Nonempty Y] (G : SimpleGraph V) (S : Finset V)
    (d : ℕ) (hd : 16*Fintype.card Y ≤ 2^d) (hs : 0 < S.card) :
    8 * count (fun p : Y × Y → Bool => paletteFail G S d p) ≤
      Fintype.card (Y × Y → Bool) := by
  let y := Classical.arbitrary Y
  let B (f : S → Y) := colorsOn G S (fun i => if h : i ∈ S then f ⟨i,h⟩ else y)
  let Q (f : S → Y) (p : Y × Y → Bool) :=
    d*S.card ≤ (B f).card ∧ ∃ c, ∀ e ∈ B f, p e = c
  have he : count (fun p : Y × Y → Bool => paletteFail G S d p) ≤
      ∑ f, count (Q f) := by
    refine le_trans (count_le ?_) (count_union Q)
    rintro p ⟨g,hg,hc⟩
    let f : S → Y := fun i => g i
    have hh : B f = colorsOn G S g := by
      apply image_congr
      intro e he
      obtain ⟨_,h₁,h₂⟩ := mem_part.mp he
      simp only [dif_pos h₁,dif_pos h₂,f]
    exact ⟨f,by unfold Q; rw [hh]; exact ⟨hg,hc⟩⟩
  have h (f : S → Y) : 2^(d*S.card)*count (Q f) ≤ 2*Fintype.card (Y × Y → Bool) := by
    by_cases h : d*S.card ≤ (B f).card
    · exact (Nat.mul_le_mul_left _ (count_le (fun _ hg => hg.2))).trans (count_mono (B f) h)
    simp [Q,h,count,hits]
  have h₁ := sum_le_sum (s := univ) (fun f _ => h f)
  rw [←mul_sum,sum_const,card_univ,smul_eq_mul,Fintype.card_fun (α := ↥S),
    Fintype.card_coe] at h₁
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(d*S.card))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left 8 ((Nat.mul_le_mul_left _ he).trans h₁)).trans ?_
  have h₂ := (Nat.mul_le_mul_right (Fintype.card Y ^ S.card)
    (Nat.le_self_pow hs.ne' 16)).trans (show 16^S.card * Fintype.card Y ^ S.card ≤ (2^d)^S.card by rw [←mul_pow]; exact Nat.pow_le_pow_left hd S.card)
  rw [←pow_mul] at h₂
  linarith only [Nat.mul_le_mul_right (Fintype.card (Y × Y → Bool)) h₂]

end Palette

theorem neighbor_labels (F : SimpleGraph V) (D : ℕ) (h : ∀ i, val F i ≤ D) :
    ∃ c : V → Fin (D*D+1), ∀ i, Set.InjOn c ↑(F.neighborFinset i) := by
  let T (i : V) := (F.neighborFinset i).biUnion (fun j => F.neighborFinset j)
  have hn (i : V) : (F.neighborFinset i).card ≤ D := by
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact h i
  have ht (i : V) : (T i).card < D*D+1 := by
    refine Nat.lt_succ_of_le (card_biUnion_le.trans ?_)
    refine (sum_le_sum (fun j _ => hn j)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hn _)
  have hs : ∀ ⦃i k⦄, k ∈ T i → i ∈ T k := by
    intro i k h
    obtain ⟨j,h₁,h₂⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨j,(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp h₂).symm,
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp h₁).symm⟩
  obtain ⟨c,hc⟩ := separated T (Nat.succ_pos _) ht hs
  refine ⟨c,fun i j hj k hk he => ?_⟩
  exact by_contradiction (fun h => hc (mem_biUnion.mpr
    ⟨i,(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hj).symm,hk⟩) h he)

omit [Fintype V] in
theorem mono_host {Y : Type} [LinearOrder Y] {G : SimpleGraph V} {F : SimpleGraph W}
    (h : Hosts F G) (l : W → Y) (p : Y × Y → Bool) :
    ∃ (f : V → W) (c : Bool), Function.Injective f ∧
      ∀ ⦃i j⦄, G.Adj i j → F.Adj (f i) (f j) ∧ p (canonical (l (f i)) (l (f j))) = c := by
  let R : SimpleGraph W := {
    Adj := fun i j => F.Adj i j ∧ p (canonical (l i) (l j)) = true
    symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [canonical_comm]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  rcases h R (fun _ _ h => h.1) with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · exact ⟨f,true,f.injective,fun _ _ h => f.toHom.map_adj h⟩
  refine ⟨f,false,f.injective,?_⟩
  intro i j hij
  obtain ⟨h₁,h₂⟩ := (sdiff_adj _ _ _ _).mp (f.toHom.map_adj hij)
  exact ⟨h₁,Bool.eq_false_iff.mpr (fun he => h₂ ⟨h₁,he⟩)⟩

omit [Fintype V] in
theorem hit_blocks {A : Finset (Finset V)} (ha : disjointFamily A)
    (U : Finset V) : (sel A (fun S => ∃ i ∈ S, i ∈ U)).card ≤ U.card := by
  let B := sel A (fun S => ∃ i ∈ S, i ∈ U)
  have pick (S : B) : ∃ i ∈ S.val, i ∈ U := (mem_sel.mp S.property).2
  choose p hp hu using pick
  have hh : Function.Injective (fun S : B => (⟨p S,hu S⟩ : ↥U)) := by
    intro S T he
    have hh : p S = p T := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (ha S.val (mem_sel.mp S.property).1 T.val (mem_sel.mp T.property).1 hn)
      (hp S) (by rw [hh]; exact hp T)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hh

omit [Fintype V] in
theorem image_blocks {A : Finset (Finset V)} (ha : disjointFamily A)
    (he : ∀ S ∈ A, S.Nonempty) (T : Finset (Finset W)) (f : V → W)
    (hf : Function.Injective f) : (sel A (fun S => S.image f ∈ T)).card ≤ T.card := by
  let B := sel A (fun S => S.image f ∈ T)
  have hh : Set.InjOn (fun S : Finset V => S.image f) ↑B := by
    intro S hs U hu heq
    have hs' := (mem_sel.mp hs).1
    have hu' := (mem_sel.mp hu).1
    obtain ⟨i,hi⟩ := he _ hs'
    change S.image f = U.image f at heq
    have h' : f i ∈ U.image f := by rw [←heq]; exact mem_image_of_mem f hi
    obtain ⟨j,hj,hij⟩ := mem_image.mp h'
    by_contra hn
    exact disjoint_left.mp (ha S hs' U hu' hn) hi (hf hij ▸ hj)
  have hsub : B.image (fun S => S.image f) ⊆ T := by
    intro u hu
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
    exact (mem_sel.mp hS).2
  exact (card_image_of_injOn hh).symm.trans_le (card_le_card hsub)

theorem active_bound (G : SimpleGraph V) : (active G).card ≤ 2*G.edgeSet.ncard := by
  calc
    _ = ∑ _v ∈ active G, 1 := by simp
    _ ≤ _ := by
      refine le_trans (sum_le_sum ?_) (val_total_le G (active G))
      intro i hi
      obtain ⟨_,h⟩ := (mem_support _).mp (mem_active.mp hi)
      exact val_pos h

theorem palette_block [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    {S : Finset V} {s d t B C : ℕ} (hh : minimalPart G s S) (ht : S.card = t)
    (hs : 4*d ≤ s) (g : W → Fin B) (h : W → Fin C)
    (hc : ∀ i, Set.InjOn h ↑(F.neighborFinset i))
    (p : Fin (B*C) × Fin (B*C) → Bool) (f : V → W)
    (hf : Function.Injective f) (U : Finset W) (ha : ∀ i ∈ S, f i ∈ U)
    (he : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → F.Adj (f i) (f j))
    (c : Bool) 
    (hm : ∀ ⦃i j⦄, G.Adj i j →
      p (canonical (finProdFinEquiv (g (f i),h (f i))) (finProdFinEquiv (g (f j),h (f j)))) = c)
    (hbad : ¬paletteFail G S d p) : 
    S.image f ∈ sel (growth U (fun i => F.neighborFinset i) t)
      (fun T => T.card = t ∧ repeatTest g T) := by
  have he' : (S.image f).card = S.card := card_image_of_injective _ hf
  refine mem_sel.mpr ⟨ht ▸ growth_mem (minimalPart_link hh) _ _ f ha
    (fun i hi j hj h => (mem_neighborFinset _ _ _).mpr (he i hi j hj (join_arcs.mp h))),he'.trans ht,?_⟩
  by_contra hx
  let l (i : V) := finProdFinEquiv (g (f i),h (f i))
  have hl (i j) (hij : l i = l j) : g (f i) = g (f j) ∧ h (f i) = h (f j) :=
    Prod.mk.inj (finProdFinEquiv.injective hij)
  have hrep : 4*(repeated S l).card ≤ S.card := by
    have hsi : (repeated S l).image f ⊆ repeated (S.image f) g := by
      intro i hi
      obtain ⟨i,hi₀,rfl⟩ := mem_image.mp hi
      obtain ⟨hi,j,hj,hij,hij'⟩ := mem_sel.mp hi₀
      exact mem_sel.mpr ⟨mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,hf.ne hij,(hl i j hij').1⟩
    have h₁ := (card_le_card hsi).trans (repeated_card _ _)
    rw [card_image_of_injective _ hf,he'] at h₁
    unfold repeatTest at hx
    rw [he'] at hx
    have h₂ := card_image_le (s := S.image f) (f := g)
    rw [he'] at h₂
    omega
  have hinj : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, G.Adj i j → G.Adj i k → l j = l k → j = k := by
    intro i hi j hj k hk hj' hk' h
    exact hf (hc _ ((mem_neighborFinset _ _ _).mpr (he i hi j hj hj'))
      ((mem_neighborFinset _ _ _).mpr (he i hi k hk hk')) (hl _ _ h).2)
  have hb := (Nat.mul_le_mul_right S.card hs).trans (colors_lower hh l hrep hinj)
  rw [mul_assoc] at hb
  refine hbad ⟨l,Nat.le_of_mul_le_mul_left hb (by decide),c,?_⟩
  intro e he
  obtain ⟨e,he₀,rfl⟩ := mem_image.mp he
  exact hm (mem_part.mp he₀).1

theorem palette_obstruction [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    {A : Finset (Finset V)} {s t K D b d : ℕ}
    (h : Hosts F G) (ha : disjointFamily A)
    (hS : ∀ S ∈ A, S.card = t ∧ minimalPart G s S)
    (hs : 4*d ≤ s) (ht : t ≤ K) (hp : 0 < t) (hd : 0 < D)
    (hb : 0 < b) (hb' : K ≤ b^8) (hb'' : K*D*D*K ≤ b)
    (hd' : 16*(b^8*(D*D+1)) ≤ 2^d) :
    D*A.card ≤ 8*F.edgeSet.ncard := by
  let J := interior F (fun i => val F i ≤ D)
  have hc : ∀ i, val J i ≤ D := by
    intro i
    by_cases hi : val F i ≤ D
    · exact (val_mono (interior_le _ _) _).trans hi
    rw [val_eq]
    by_contra! h
    obtain ⟨j,hj⟩ := (mem_support J).mp ((J.degree_pos_iff_mem_support _).mp (Nat.zero_le D |>.trans_lt h))
    exact hi hj.2.1
  let N (i : W) := J.neighborFinset i
  have hn (i : W) : (N i).card ≤ D := by
    unfold N
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact hc i
  obtain ⟨g,hg⟩ := growth_labels (active F) N D K b t hn hd ht hp hb hb' hb''
  obtain ⟨k,hk⟩ := neighbor_labels J D hc
  let T := sel (growth (active F) N t) (fun S => S.card = t ∧ repeatTest g S)
  have : NeZero (b^8*(D*D+1)) := ⟨by positivity⟩
  have h₀ (S) (hs : S ∈ A) := palette_small (Y := Fin (b^8*(D*D+1))) G S d
    (by rw [Fintype.card_fin]; exact hd') (hp.trans_eq (hS S hs).1.symm)
  obtain ⟨p,hp'⟩ := some_few A (fun p S => paletteFail G S d p) 8 h₀
  let l (x : W) := finProdFinEquiv (g x,k x)
  obtain ⟨f,c,hf,hm⟩ := mono_host h l p
  let U := sel univ (fun i => D < val F (f i))
  let A₁ := sel A (fun S => paletteFail G S d p)
  let A₂ := sel A (fun S => ∃ i ∈ S, i ∈ U)
  let A₃ := sel A (fun S => S.image f ∈ T)
  have h₁ : 8*A₁.card ≤ A.card := hp'
  have h₂ : D*A₂.card ≤ 2*F.edgeSet.ncard :=
    (Nat.mul_le_mul_left _ (hit_blocks ha U)).trans (expensive F f hf D)
  have h₃ : D*A₃.card ≤ 2*F.edgeSet.ncard :=
    (Nat.mul_le_mul_left _ (image_blocks ha (fun S hs =>
      card_pos.mp (hp.trans_eq (hS S hs).1.symm)) T f hf)).trans (hg.trans (active_bound F))
  have hsub : A ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro S hS'
    obtain ⟨ht',hh⟩ := hS S hS'
    by_cases h₁ : paletteFail G S d p
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨hS',h₁⟩))
    by_cases h₂ : ∃ i ∈ S, i ∈ U
    · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨hS',h₂⟩))
    have hj (i) (hi : i ∈ S) : val F (f i) ≤ D := by
      exact le_of_not_gt (fun h => h₂ ⟨i,hi,mem_sel.mpr ⟨mem_univ _,h⟩⟩)
    have hactive (i) (hi : i ∈ S) : f i ∈ active F := by
      obtain ⟨j,hj⟩ := (mem_support _).mp (mem_active.mp (minimalPart_support hh hi))
      exact mem_active.mpr ((mem_support _).mpr ⟨_,(hm hj).1⟩)
    exact mem_union_right _ (mem_sel.mpr ⟨hS',palette_block hh ht' hs g k hk p f hf _
      hactive (fun i hi j hj' h => ⟨(hm h).1,hj i hi,hj j hj'⟩) c (fun _ _ h => (hm h).2) h₁⟩)
  have hm' := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [Nat.mul_le_mul_left D hm',Nat.mul_le_mul_left D h₁,h₂,h₃,Nat.zero_le F.edgeSet.ncard]

theorem family_bound [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    {A : Finset (Finset V)} {s K D b d : ℕ}
    (h : Hosts F G) (ha : boundedFamily G s K A)
    (hs : 4*d ≤ s) (hd : 0 < D)
    (hb : 0 < b) (hb' : K ≤ b^8) (hb'' : K*D*D*K ≤ b)
    (hd' : 16*(b^8*(D*D+1)) ≤ 2^d) :
    D*A.card ≤ (K+1)*(8*F.edgeSet.ncard) := by
  let T (t : ℕ) := sel A (fun S => S.card = t)
  have he : A ⊆ (range (K+1)).biUnion T := by
    intro S h
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le (ha.2 S h).1),mem_sel.mpr ⟨h,rfl⟩⟩
  have hh (t) (ht : t ∈ range (K+1)) : D*(T t).card ≤ 8*F.edgeSet.ncard := by
    by_cases h' : (T t).Nonempty
    · obtain ⟨S,hS⟩ := h'
      obtain ⟨h₀,h₁⟩ := mem_sel.mp hS
      have h₂ := (ha.2 S h₀).2
      have h₃ : 0 < t := (Nat.zero_le _ |>.trans_lt (minimalPart_size h₂)).trans_eq h₁
      have h₄ : disjointFamily (T t) :=
        fun _ h _ h' => ha.1 _ (mem_sel.mp h).1 _ (mem_sel.mp h').1
      exact palette_obstruction h h₄ (fun U hu =>
        ⟨(mem_sel.mp hu).2,(ha.2 _ (mem_sel.mp hu).1).2⟩)
        hs (Nat.le_of_lt_succ (mem_range.mp ht)) h₃ hd hb hb' hb'' hd'
    rw [not_nonempty_iff_eq_empty.mp h',card_empty,mul_zero]
    exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,card_range,smul_eq_mul])

theorem delete_family {G : SimpleGraph V} {A : Finset (Finset V)} {s K P : ℕ}
    (h : ∀ i ∈ G.support, val G i ≤ P) (ha : boundedFamily G s K A)
    (he : ∀ S : Finset V, S.card ≤ K → (∀ T ∈ A, Disjoint S T) → (part G S).card ≤ s*S.card) :
    ∃ J ≤ G, G.edgeSet.ncard ≤ J.edgeSet.ncard + P*(A.card*K) ∧
      ∀ S : Finset V, S.card ≤ K → (part J S).card ≤ s*S.card := by
  let U := A.biUnion id
  let J := interior G (· ∉ U)
  have hj : J ≤ G := interior_le _ _
  refine ⟨J,hj,?_,?_⟩
  · have hh : U.card ≤ A.card*K := by
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum (fun S hs => (ha.2 S hs).1)).trans_eq (by rw [sum_const,smul_eq_mul])
    have h₀ (i) (hi : i ∈ U) : val (G \ J) i ≤ P := by
      obtain ⟨S,hS,hi⟩ := mem_biUnion.mp hi
      exact (val_mono sdiff_le i).trans (h i (mem_active.mp
        (minimalPart_support (ha.2 _ hS).2 hi)))
    have hc : (G \ J).edgeSet.ncard ≤ ∑ i ∈ U, val (G \ J) i := by
      apply cover_bound
      intro i j h
      obtain ⟨h,h'⟩ := (sdiff_adj _ _ _ _).mp h
      exact by_contradiction (fun hh => h' ⟨h,(not_or.mp hh).1,(not_or.mp hh).2⟩)
    have h₁ := hc.trans (sum_le_sum h₀)
    rw [sum_const,smul_eq_mul,mul_comm] at h₁
    have := h₁.trans (Nat.mul_le_mul_left _ hh)
    have := cut_sum hj
    omega
  · intro S hs
    have hsub : part J S ⊆ part G (S \ U) := by
      intro i hi
      obtain ⟨ha,hb,hc⟩ := mem_part.mp hi
      exact mem_part.mpr ⟨ha.1,mem_sdiff.mpr ⟨hb,ha.2.1⟩,mem_sdiff.mpr ⟨hc,ha.2.2⟩⟩
    have ht : (S \ U).card ≤ S.card := card_le_card sdiff_subset
    refine (card_le_card hsub).trans ((he _ (ht.trans hs) ?_).trans (Nat.mul_le_mul_left _ ht))
    exact fun T hT => disjoint_left.mpr (fun _ hi hj =>
      (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨T,hT,hj⟩))

def lg (q : ℕ) := Nat.log 2 q + 1
def threshold (q : ℕ) := 4*(23000 * lg q)

theorem low_family [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    {A : Finset (Finset V)} {q : ℕ} (hq : 64 ≤ q)
    (h : Hosts F G) (ha : boundedFamily G (threshold q) (q^256) A)
    (hf : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard) :
    4*(q^210*(A.card*q^256)) ≤ G.edgeSet.ncard := by
  have hp : 0 < q := by omega
  have hb : q^256 ≤ (q^2560)^8 := by
    exact (Nat.pow_le_pow_right hp (by decide : 256 ≤ 2560)).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  have he : q^256*q^1024*q^1024*q^256 ≤ q^2560 := by
    rw [←pow_add,←pow_add,←pow_add]
  have hd : 16*((q^2560)^8*(q^1024*q^1024+1)) ≤ 2^(23000 * lg q) := by
    have hh : q^1024*q^1024+1 ≤ q^2049 := by
      rw [←pow_add,show 1024+1024 = 2048 from rfl,pow_succ q 2048]
      have h := Nat.mul_le_mul_left (q^2048) (by omega : 2 ≤ q)
      have := pow_pos hp 2048
      omega
    calc
      _ ≤ q*((q^2560)^8*q^2049) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hh)
      _ ≤ q^23000 := by
        rw [←pow_mul,←pow_add,←pow_succ']
        exact Nat.pow_le_pow_right hp (by decide)
      _ ≤ _ := by
        rw [mul_comm 23000,pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le _
  have h₀ := family_bound h ha (d := 23000*lg q) le_rfl (pow_pos hp _) 
    (pow_pos hp _) hb he hd
  have h₁ : q^1024*A.card ≤ q^260*G.edgeSet.ncard := by
    refine h₀.trans ?_
    have hh : q^256+1 ≤ q^257 := by
      rw [pow_succ q 256]
      have := pow_pos hp 256
      have := Nat.mul_le_mul_left (q^256) (by omega : 2 ≤ q)
      omega
    have hk : 8*F.edgeSet.ncard ≤ q^3*G.edgeSet.ncard := by
      rw [show 3 = 2+1 from rfl,pow_succ',mul_assoc]
      exact Nat.mul_le_mul (by omega) hf
    refine (Nat.mul_le_mul hh hk).trans ?_
    rw [←mul_assoc,←pow_add]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 260)
  refine le_trans ?_ h₁
  rw [mul_comm A.card,←mul_assoc (q^210),←mul_assoc 4,←mul_assoc,←pow_add]
  refine Nat.mul_le_mul_right _ ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega : 4 ≤ q))).trans ?_
  rw [←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right hp (by decide)

def Local (q : ℕ) (H : SimpleGraph V) : Prop :=
  (∀ i ∈ H.support, q ≤ 1024 * val H i ∧ val H i ≤ q^210) ∧
  ∀ S : Finset V, S.card ≤ q^256 → (part H S).card ≤ threshold q * S.card

theorem local_extract [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    {q : ℕ} (hq : 64 ≤ q) (h : Hosts F G) (hg : Low q G)
    (hf : F.edgeSet.ncard ≤ q^2 * G.edgeSet.ncard) :
    ∃ B ≤ G, Local q B ∧ G.edgeSet.ncard ≤ 2*B.edgeSet.ncard := by
  obtain ⟨A,ha,he⟩ := best_family G (threshold q) (q^256)
  have hc := low_family hq h ha hf
  obtain ⟨J,hj,h₀,h₁⟩ := delete_family hg.2.1 ha he
  obtain ⟨B,hb,hcost,hmin⟩ := peel J (fun _ => q) 1024
  have hh : B ≤ G := hb.trans hj
  refine ⟨B,hh,⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hij⟩ := (mem_support _).mp hi
    exact ⟨hmin i hi,(val_mono hh _).trans (hg.2.1 i ((mem_support _).mpr ⟨_,hh hij⟩))⟩
  · intro S hs
    refine le_trans (card_le_card ?_) (h₁ S hs)
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_part.mp hi
    exact mem_part.mpr ⟨hb h₁,h₂⟩
  have he' := (cost_mono hj _).trans (thick_cost hg.1)
  omega

theorem low_of_local (localBound : ∀ M : ℕ, ∃ d : ℕ, ∀ q ≥ d,
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin m)),
    Local q G → lightSide G (2*q) → Hosts F G → M*q*G.edgeSet.ncard ≤ F.edgeSet.ncard) :
    BandBound (@Low) := by
  intro M
  obtain ⟨d,h⟩ := localBound (2*M)
  refine ⟨max d (max 64 M),?_⟩
  intro q hq n m G F hg hf
  by_contra! h'
  have he : F.edgeSet.ncard ≤ q^2*G.edgeSet.ncard := by
    rw [sq]
    exact h'.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨B,hb,hg',he⟩ := local_extract (by omega) hf hg he
  have hl : lightSide B (2*q) := fun {i j} e => (hg.2.2 (hb e)).imp
    (fun h => (val_mono hb i).trans h) (fun h => (val_mono hb j).trans h)
  have h₀ := h q (by omega) n m B F hg' hl (hf.mono (.of_le hb))
  linarith only [h',h₀,Nat.mul_le_mul_left (M*q) he]

section SmallSets
variable {X Y : Type}
def affordable (A : Finset X) (w : X → ℕ) (n e : ℕ) :=
  sel A.powerset (fun S => S.card ≤ n ∧ (∑ i ∈ S, w i) ≤ e)

theorem mem_affordable {S A : Finset X} {w : X → ℕ} {n e : ℕ} :
    S ∈ affordable A w n e ↔ S ⊆ A ∧ S.card ≤ n ∧ (∑ i ∈ S, w i) ≤ e :=
  by simp [affordable,mem_sel]

theorem affordable_bound (A : Finset X) (w : X → ℕ) (n e D R : ℕ) 
    (hd : 0 < D) (hr : 0 < R)
    (h : (∑ i ∈ A, ((R : ℝ)^w i)⁻¹) ≤ D*(n : ℝ)) :
    (affordable A w n e).card ≤ (3*D)^n * R^e := by
  let g (i : X) := ((D : ℝ) * (R:ℝ)^w i)⁻¹
  have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have hg (i) : 0 ≤ g i := by unfold g; positivity
  have hs : ∑ i ∈ A, g i ≤ (n:ℝ) := by
    unfold g
    simp only [mul_inv_rev,←sum_mul]
    rw [mul_comm]
    exact (inv_mul_le_iff₀ (by positivity : 0 < (D:ℝ))).mpr h
  have ht (S : Finset X) (hS : S ∈ affordable A w n e) :
      1 ≤ ((D:ℝ)^n * (R:ℝ)^e) * ∏ i ∈ S, g i := by
    obtain ⟨_,hc,he⟩ := mem_affordable.mp hS
    unfold g
    rw [prod_inv_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,←div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr
      (mul_le_mul (pow_le_pow_right₀ hd' hc) (pow_le_pow_right₀ hr' he)
        (by positivity) (by positivity))

  have he : (∑ S ∈ A.powerset, ∏ i ∈ S, g i) ≤ (3:ℝ)^n := calc
    _ = ∏ i ∈ A, (g i + 1) := (prod_add_one _).symm
    _ ≤ ∏ i ∈ A, Real.exp (g i) := prod_le_prod
      (fun i _ => add_nonneg (hg i) zero_le_one) (fun i _ => Real.add_one_le_exp _)
    _ = _ := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (n:ℝ) := Real.exp_le_exp.mpr hs
    _ = (Real.exp 1)^n := by rw [←Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hx : (∑ S ∈ affordable A w n e, ∏ i ∈ S, g i) ≤
      ∑ S ∈ A.powerset, ∏ i ∈ S, g i :=
    sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_sel.mp h).1)
      (fun S _ _ => prod_nonneg (fun i _ => hg i))
  have h₀ := sum_le_sum ht
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at h₀
  have hh : ((affordable A w n e).card : ℝ) ≤ (3*(D:ℝ))^n * (R:ℝ)^e :=
    h₀.trans ((mul_le_mul_of_nonneg_left (hx.trans he) (by positivity)).trans_eq (by ring))
  exact_mod_cast hh

def smalls (A : Finset X) (n : ℕ) := sel A.powerset (fun S => S.card ≤ n)

theorem mem_smalls {A S : Finset X} {n : ℕ} : S ∈ smalls A n ↔ S ⊆ A ∧ S.card ≤ n :=
  by simp [smalls,mem_sel]

theorem smalls_bound (A : Finset X) {n D : ℕ} (hd : 0 < D) (hc : A.card ≤ D*n) :
    (smalls A n).card ≤ (3*D)^n := by
  have he : smalls A n = affordable A (fun _ => 0) n 0 := by
    ext; simp [mem_smalls,mem_affordable]
  rw [he]
  refine (affordable_bound _ _ _ _ D 1 hd (by decide) ?_).trans_eq (by simp)
  simp only [pow_zero,inv_one,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem geometric₂ (n : ℕ) : ∑ j ∈ range n, ((2:ℝ)^j)⁻¹ ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',show (fun i => ((2:ℝ)^(i+1))⁻¹) = (fun i => ((2:ℝ)^i)⁻¹*(2:ℝ)⁻¹)
      from by funext i; rw [pow_succ,mul_inv]]
    rw [←sum_mul,pow_zero,inv_one]
    linarith

theorem discount_words (B : Finset Y) (w : Y → ℕ) {R : ℕ} (hr : 0 < R)
    (h : ∀ a, (B.filter (fun y => w y = a)).card ≤ R^a) :
    (∑ y ∈ B, (((2*R:ℕ) : ℝ)^w y)⁻¹) ≤ 2 := by
  let m := B.sup w + 1
  have hh (i) (hi : i ∈ B) : w i ∈ range m := mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [←sum_fiberwise_of_maps_to hh]
  refine le_trans (sum_le_sum ?_) (geometric₂ m)
  intro j hj
  let A := B.filter (fun y => w y = j)
  calc
    _ = ∑ _y ∈ A, (((2*R:ℕ) : ℝ)^j)⁻¹ := by
      exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ ≤ (R:ℝ)^j * (((2*R:ℕ) : ℝ)^j)⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (by positivity)
    _ = _ := by
      push_cast
      rw [mul_pow]
      field_simp

theorem pair_words (A : Finset X) (B : Finset Y) (w : Y → ℕ) {R D n e : ℕ}
    (hr : 0 < R) (hd : 0 < D) (hc : A.card ≤ D*n)
    (h : ∀ a, (B.filter (fun y => w y = a)).card ≤ R^a) :
    (affordable (A ×ˢ B) (fun x => w x.2) n e).card ≤ (3*(2*D))^n * (2*R)^e := by
  refine affordable_bound _ _ _ _ _ _ (by positivity) (by positivity) ?_
  rw [sum_product]
  refine (sum_le_sum (fun _ _ => discount_words B w hr h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  push_cast
  linarith [show (A.card : ℝ) ≤ D*(n:ℝ) by exact_mod_cast hc]
end SmallSets

/- Component entropy. Encode a spanning forest and the types of its chunks.
We count unlabelled copies through recodings rather than all injections. -/
section Chunks
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def both (E : Finset (X × X)) := E ∪ E.image Prod.swap
def ends (E : Finset (X × X)) := E.image Prod.fst ∪ E.image Prod.snd
def relabel (E : Finset (X × X)) (f : X → Y) := E.image (fun i => (f i.1,f i.2))

theorem mem_both {E : Finset (X × X)} {i j : X} :
    (i,j) ∈ both E ↔ joinPair E i j := by
  simp [both,joinPair,Prod.ext_iff]

theorem mem_ends {E : Finset (X × X)} {i : X} : i ∈ ends E ↔ ∃ j, joinPair E i j := by
  simp [ends,joinPair,exists_or]

omit [DecidableEq X] in
theorem mem_relabel {E : Finset (X × X)} {f : X → Y} {i j : Y} :
    (i,j) ∈ relabel E f ↔ ∃ a b, (a,b) ∈ E ∧ f a = i ∧ f b = j := by
  simp [relabel]

theorem one_end {E : Finset (X × X)} {i j : X} (h : (i,j) ∈ E) :
    i ∈ ends E ∧ j ∈ ends E :=
  ⟨mem_ends.mpr ⟨j,Or.inl h⟩,mem_ends.mpr ⟨i,Or.inr h⟩⟩

omit [DecidableEq X] in
theorem flip_join {E : Finset (X × X)} {i j : X} (h : joinPair E i j) :
    joinPair E j i := h.symm

theorem linked_closed {E : Finset (X × X)} {S : Finset X} (h : linked E S)
    (P : X → Prop) (closed : ∀ i j, joinPair E i j → P i → P j)
    (x : X) (hx : x ∈ S) (hp : P x) : ∀ i ∈ S, P i := by
  suffices hh : ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j from fun j hj => (hh _ hx _ hj).mp hp
  refine h (fun T => ∀ i ∈ T, ∀ j ∈ T, P i ↔ P j) (by simp) ?_
  intro T i j hi hj he ih
  have he' : P i ↔ P j := ⟨closed _ _ he,closed _ _ (flip_join he)⟩
  have h₀ (k) (hk : k ∈ insert j T) : P i ↔ P k := by
    rcases mem_insert.mp hk with rfl|hk
    · exact he'
    exact ih _ hi _ hk
  exact fun _ ha _ hb => (h₀ _ ha).symm.trans (h₀ _ hb)

def chunk (E : Finset (X × X)) (S : Finset X) : Prop :=
  linked E S ∧ S ⊆ ends E ∧ ∀ i ∈ S, ∀ j, joinPair E i j → j ∈ S

def chunks (E : Finset (X × X)) := sel (ends E).powerset (chunk E)

theorem mem_chunks {E : Finset (X × X)} {S : Finset X} : S ∈ chunks E ↔ chunk E S :=
  ⟨fun h => (mem_sel.mp h).2,fun h => mem_sel.mpr ⟨mem_powerset.mpr h.2.1,h⟩⟩

theorem chunk_equal {E : Finset (X × X)} {S T : Finset X} (hs : chunk E S) (ht : chunk E T)
    {i : X} (hi : i ∈ S) (hj : i ∈ T) : S = T :=
  Subset.antisymm
    (fun _ hx => linked_closed hs.1 (· ∈ T) (fun _ _ h hu => ht.2.2 _ hu _ h) _ hi hj _ hx)
    (fun _ hx => linked_closed ht.1 (· ∈ S) (fun _ _ h hu => hs.2.2 _ hu _ h) _ hj hi _ hx)

theorem chunk_of_mem {E : Finset (X × X)} {i : X} (hi : i ∈ ends E) :
    ∃ S ∈ chunks E, i ∈ S := by
  let A := sel (ends E).powerset (fun T => i ∈ T ∧ linked E T)
  have he : {i} ∈ A := mem_sel.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
    mem_singleton_self _,fun _ h _ => h i⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image A Finset.card ⟨_,he⟩
  obtain ⟨h₀,h₁,h₂⟩ := mem_sel.mp hs
  have hsub := mem_powerset.mp h₀
  refine ⟨S,mem_chunks.mpr ⟨h₂,hsub,?_⟩,h₁⟩
  intro u hu v h
  by_contra hn
  have hh : insert v S ∈ A := mem_sel.mpr
    ⟨mem_powerset.mpr (insert_subset (mem_ends.mpr ⟨_,flip_join h⟩) hsub),
      mem_insert_of_mem h₁,fun P a b => b _ _ _ hu hn h (h₂ P a b)⟩
  have := hm _ hh
  rw [card_insert_of_notMem hn] at this
  omega

theorem chunk_disjoint (E : Finset (X × X)) : (chunks E : Set (Finset X)).PairwiseDisjoint id := by
  intro S hs T ht hne
  exact disjoint_left.mpr (fun _ h₁ h₂ =>
    hne (chunk_equal (mem_chunks.mp hs) (mem_chunks.mp ht) h₁ h₂))

theorem chunks_vertices (E : Finset (X × X)) : ∑ S ∈ chunks E, S.card = (ends E).card := by
  have he : (chunks E).biUnion id = ends E := by
    ext i
    rw [mem_biUnion]
    exact ⟨fun ⟨S,hs,hi⟩ => (mem_chunks.mp hs).2.1 hi,chunk_of_mem⟩
  exact (card_biUnion (chunk_disjoint E)).symm.trans (congrArg Finset.card he)

theorem chunks_arcs (E : Finset (X × X)) :
    ∑ S ∈ chunks E, (insidePairs E S).card = E.card := by
  have he : (chunks E).biUnion (insidePairs E) = E := by
    ext ⟨i,j⟩
    rw [mem_biUnion]
    refine ⟨fun ⟨_,_,hi⟩ => (mem_inter.mp hi).1,fun h => ?_⟩
    obtain ⟨S,hs,hi⟩ := chunk_of_mem (one_end h).1
    exact ⟨S,hs,mem_inter.mpr ⟨h,mem_product.mpr ⟨hi,(mem_chunks.mp hs).2.2 _ hi _ (Or.inl h)⟩⟩⟩
  have hd : (chunks E : Set (Finset X)).PairwiseDisjoint (insidePairs E) := by
    intro S hs T ht hn
    exact disjoint_left.mpr (fun _ h₁ h₂ =>
      hn (chunk_equal (mem_chunks.mp hs) (mem_chunks.mp ht)
        (mem_product.mp (mem_inter.mp h₁).2).1 (mem_product.mp (mem_inter.mp h₂).2).1))
  exact (card_biUnion hd).symm.trans (congrArg Finset.card he)

theorem spanning_tree {E : Finset (X × X)} {S : Finset X} (h : linked E S) :
    ∃ T ⊆ both E, T.card ≤ 2*S.card ∧
      ∀ P : X → Prop, (∀ ⦃i j⦄, (i,j) ∈ T → P i → P j) →
      ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j := by
  refine h (fun U => ∃ T ⊆ both E, T.card ≤ 2*U.card ∧
      ∀ P : X → Prop, (∀ ⦃i j⦄, (i,j) ∈ T → P i → P j) →
      ∀ i ∈ U, ∀ j ∈ U, P i ↔ P j) ?_ ?_
  · exact fun _ => ⟨∅,empty_subset _,by simp,by simp⟩
  intro U i j hi hj he ih
  obtain ⟨T,ht,hc,hp⟩ := ih
  refine ⟨insert (i,j) (insert (j,i) T),insert_subset (mem_both.mpr he)
    (insert_subset (mem_both.mpr (flip_join he)) ht),?_,?_⟩
  · rw [card_insert_of_notMem hj]
    have h₀ := card_insert_le (i,j) (insert (j,i) T)
    have h₁ := card_insert_le (j,i) T
    omega
  intro P hc
  have h₀ (k) (hk : k ∈ insert j U) : P i ↔ P k := by
    rcases mem_insert.mp hk with rfl|hk
    · exact ⟨hc (mem_insert_self _ _),hc (mem_insert_of_mem (mem_insert_self _ _))⟩
    exact hp P (fun _ _ h => hc (mem_insert_of_mem (mem_insert_of_mem h))) _ hi _ hk
  exact fun _ h _ h' => (h₀ _ h).symm.trans (h₀ _ h')

theorem spanning_forest (E : Finset (X × X)) :
    ∃ T ⊆ both E, T.card ≤ 2*(ends E).card ∧
      ∀ P : X → Prop, (∀ ⦃i j⦄, (i,j) ∈ T → P i → P j) →
      ∀ S ∈ chunks E, ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j := by
  choose! T ht hc hp using fun S (hs : S ∈ chunks E) => spanning_tree (mem_chunks.mp hs).1
  refine ⟨(chunks E).biUnion T,?_,?_,?_⟩
  · intro i hi
    obtain ⟨S,hs,hi'⟩ := mem_biUnion.mp hi
    exact ht _ hs hi'
  · refine card_biUnion_le.trans ((sum_le_sum hc).trans_eq ?_)
    rw [←mul_sum,chunks_vertices]
  exact fun P h S hs => hp _ hs P (fun _ _ he => h (mem_biUnion.mpr ⟨_,hs,he⟩))
end Chunks

section Recode
variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y]

def mapsChunk (E : Finset (X × X)) (S T : Finset X) (f : X → X) : Prop :=
  S.image f = T ∧ Set.InjOn f ↑S ∧
  ∀ i ∈ S, ∀ j ∈ S, ((i,j) ∈ E ↔ (f i,f j) ∈ E)

theorem maps_edge {E : Finset (X × X)} {S T : Finset X} {f : X → X}
    (h : mapsChunk E S T f) :
    (insidePairs E S).card = (insidePairs E T).card := by
  let g (i : X × X) := (f i.1,f i.2)
  have he : (insidePairs E S).image g = insidePairs E T := by
    ext ⟨i,j⟩
    constructor
    · intro hi
      obtain ⟨⟨a,b⟩,hab,hg⟩ := mem_image.mp hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (f a,f b) = (i,j) from hg)
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hab
      obtain ⟨ha,hb⟩ := mem_product.mp h₂
      refine mem_inter.mpr ⟨(h.2.2 _ ha _ hb).mp h₁,?_⟩
      rw [← h.1]
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
    intro hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    rw [← h.1] at h₂
    obtain ⟨ha,hb⟩ := mem_product.mp h₂
    obtain ⟨a,ha',hi⟩ := mem_image.mp ha
    obtain ⟨b,hb',hj⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨(a,b),mem_inter.mpr
      ⟨(h.2.2 _ ha' _ hb').mpr (by rw [hi,hj]; exact h₁),mem_product.mpr ⟨ha',hb'⟩⟩,
      Prod.ext hi hj⟩
  have hh : Set.InjOn g ↑(insidePairs E S) := by
    intro i hi j hj h'
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_inter.mp hi).2
    obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_inter.mp hj).2
    exact Prod.ext (h.2.1 h₁ h₃ (congrArg Prod.fst h')) (h.2.1 h₂ h₄ (congrArg Prod.snd h'))
  exact (card_image_of_injOn hh).symm.trans (congrArg Finset.card he)

def represents (E : Finset (X × X)) (A : Finset (Finset X)) :=
  A ⊆ chunks E ∧
  ∀ S ∈ chunks E, ∃ T ∈ A, ∃ f, mapsChunk E S T f

def distinctChunks (E : Finset (X × X)) (A : Finset (Finset X)) :=
  A ⊆ chunks E ∧ ∀ S ∈ A, ∀ T ∈ A, ∀ f, mapsChunk E S T f → S = T

theorem maps_rev {E : Finset (X × X)} {S T : Finset X} {f : X → X}
    (h : mapsChunk E S T f) : ∃ g, mapsChunk E T S g := by
  let g (i : X) := if hi : ∃ x ∈ S, f x = i then hi.choose else i
  have hg (i) (hi : i ∈ T) : g i ∈ S ∧ f (g i) = i := by
    have hh : ∃ x ∈ S, f x = i := mem_image.mp (by rw [h.1]; exact hi)
    unfold g
    rw [dif_pos hh]
    exact hh.choose_spec
  refine ⟨g,?_,?_,?_⟩
  · ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (hg _ hj).1
    intro hi
    have h' : f i ∈ T := by rw [←h.1]; exact mem_image_of_mem _ hi
    exact mem_image.mpr ⟨_,h',h.2.1 (hg _ h').1 hi (hg _ h').2⟩
  · intro i hi j hj he
    exact (hg i hi).2.symm.trans ((congrArg f he).trans (hg j hj).2)
  intro i hi j hj
  rw [h.2.2 _ (hg i hi).1 _ (hg j hj).1,(hg i hi).2,(hg j hj).2]

theorem representatives (E : Finset (X × X)) :
    ∃ A, represents E A ∧ distinctChunks E A := by
  let B := sel (chunks E).powerset (distinctChunks E)
  have he : ∅ ∈ B := mem_sel.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [distinctChunks]⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image B Finset.card ⟨_,he⟩
  have hd := (mem_sel.mp ha).2
  refine ⟨A,⟨hd.1,?_⟩,hd⟩
  intro S hs
  by_contra! h
  have hn : S ∉ A := by
    intro hh
    exact h S hh id ⟨image_id,Set.injOn_id _,by simp⟩
  have ht := insert_subset hs hd.1
  have he : insert S A ∈ B := by
    refine mem_sel.mpr ⟨mem_powerset.mpr ht,ht,?_⟩
    intro U hu T ht f hf
    rcases mem_insert.mp hu with hu'|hu' <;> rcases mem_insert.mp ht with ht'|ht'
    · exact hu'.trans ht'.symm
    · rw [hu'] at hf; exact (h _ ht' f hf).elim
    · rw [ht'] at hf; obtain ⟨g,hg⟩ := maps_rev hf; exact (h _ hu' g hg).elim
    exact hd.2 _ hu' _ ht' f hf
  have := hm _ he
  rw [card_insert_of_notMem hn] at this
  omega

structure Recoding (E : Finset (X × X)) (A : Finset (Finset X)) where
  key : Finset X → Finset X
  role : X → X
  anchor : Finset X → X
  key_mem : ∀ S ∈ chunks E, key S ∈ A
  role_map : ∀ S ∈ chunks E, mapsChunk E S (key S) role
  anchor_mem : ∀ S ∈ chunks E, anchor S ∈ S
  anchor_eq : ∀ S ∈ chunks E, ∀ T ∈ chunks E, key S = key T → role (anchor S) = role (anchor T)

theorem new_recoding [Nonempty X] {E : Finset (X × X)} {A : Finset (Finset X)}
    (ha : represents E A) : Nonempty (Recoding E A) := by
  choose! key hk h using ha.2
  choose! f hf using h
  choose! name hn using fun S (hs : S ∈ chunks E) => linked_nonempty (mem_chunks.mp hs).1
  choose! c hc hi using fun i (h : i ∈ ends E) => chunk_of_mem h
  let g (i : X) := f (c i) i
  have he (S) (hs : S ∈ chunks E) (i) (hi' : i ∈ S) : g i = f S i := by
    have hh := (mem_chunks.mp hs).2.1 hi'
    have h' := chunk_equal (mem_chunks.mp (hc i hh)) (mem_chunks.mp hs) (hi i hh) hi'
    unfold g
    rw [h']
  have hm (S) (hs : S ∈ chunks E) : mapsChunk E S (key S) g := by
    refine ⟨(image_congr (he _ hs)).trans (hf _ hs).1,?_,?_⟩
    · intro i h j h' hh
      rw [he _ hs i h,he _ hs j h'] at hh
      exact (hf _ hs).2.1 h h' hh
    intro i hi j hj
    rw [he _ hs i hi,he _ hs j hj]
    exact (hf _ hs).2.2 i hi j hj
  have hroot (S) (hs : S ∈ chunks E) : ∃ i ∈ S, g i = name (key S) :=
    mem_image.mp (by rw [(hm _ hs).1]; exact hn _ (ha.1 (hk S hs)))
  choose! root h₁ h₂ using hroot
  exact ⟨⟨key,g,root,hk,hm,h₁,fun S hs T ht h =>
    (h₂ S hs).trans ((congrArg name h).trans (h₂ T ht).symm)⟩⟩

def roots {E : Finset (X × X)} {A : Finset (Finset X)} (r : Recoding E A) (f : X → Y) :=
  (chunks E).image (fun S => (f (r.anchor S),r.key S))

def moves [DecidableEq Z] {E : Finset (X × X)} {A : Finset (Finset X)} 
    (r : Recoding E A) (c : X → Z) (T : Finset (X × X)) (f : X → Y) :=
  T.image (fun i => ((f i.1,f i.2),c (r.role i.2)))

def news (E : Finset (X × X)) (p : Y × Finset X) :=
  (insidePairs E p.2).card

theorem roots_afford {E : Finset (X × X)} {A : Finset (Finset X)} (r : Recoding E A)
    {f : X → Y} {U : Finset Y} (hinj : Set.InjOn f ↑(ends E)) 
    (h : ∀ i ∈ ends E, f i ∈ U) :
    roots r f ∈ affordable (U ×ˢ A) (news E) (ends E).card E.card := by
  let root (S) := (f (r.anchor S),r.key S)
  have he : Set.InjOn root ↑(chunks E) := by
    intro S hs T ht h'
    have h₁ := r.anchor_mem S hs
    have h₂ := r.anchor_mem T ht
    have he := hinj ((mem_chunks.mp hs).2.1 h₁) ((mem_chunks.mp ht).2.1 h₂) 
      (congrArg Prod.fst h' : f (r.anchor S) = f (r.anchor T))
    exact chunk_equal (mem_chunks.mp hs) (mem_chunks.mp ht) h₁ (he.symm ▸ h₂)
  refine mem_affordable.mpr ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨h _ ((mem_chunks.mp hs).2.1 (r.anchor_mem S hs)),r.key_mem _ hs⟩
  · refine card_image_le.trans ?_
    have hh : ∑ _S ∈ chunks E, 1 ≤ ∑ S ∈ chunks E, S.card :=
      sum_le_sum (fun S hs => card_pos.mpr (linked_nonempty (mem_chunks.mp hs).1))
    simpa [chunks_vertices] using hh
  · change (∑ i ∈ (chunks E).image root, news E i) ≤ E.card
    rw [sum_image he,←chunks_arcs E]
    exact sum_le_sum (fun S hs => (maps_edge (r.role_map _ hs)).symm.le)

def spans (T E : Finset (X × X)) := T ⊆ both E ∧
  ∀ P : X → Prop, (∀ ⦃i j⦄, (i,j) ∈ T → P i → P j) →
  ∀ S ∈ chunks E, ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j

def localNames (E : Finset (X × X)) (c : X → Z) :=
  ∀ ⦃i j k⦄, joinPair E i j → joinPair E i k → c j = c k → j = k

theorem role_adj {E : Finset (X × X)} {A : Finset (Finset X)} (r : Recoding E A)
    {i j : X} (h : joinPair E i j) : joinPair E (r.role i) (r.role j) := by
  obtain ⟨S,hs,hi⟩ := chunk_of_mem (mem_ends.mpr ⟨_,h⟩)
  have hj := (mem_chunks.mp hs).2.2 _ hi _ h
  exact h.imp ((r.role_map _ hs).2.2 i hi j hj).mp ((r.role_map _ hs).2.2 j hj i hi).mp

theorem decode [DecidableEq Z] {E T : Finset (X × X)} {A : Finset (Finset X)}
    (r : Recoding E A) (ht : spans T E) {c : X → Z} (hc : localNames E c)
    {f g : X → Y} (hg : Set.InjOn g ↑(ends E)) 
    (hroot : roots r f = roots r g) (hm : moves r c T f = moves r c T g) :
    relabel E f ⊆ relabel E g := by
  intro e he
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he
  obtain ⟨S,hs,hi⟩ := chunk_of_mem (one_end hij).1
  have hj := (mem_chunks.mp hs).2.2 i hi j (Or.inl hij)
  have he : (f (r.anchor S),r.key S) ∈ roots r g := by
    rw [←hroot]; exact mem_image.mpr ⟨_,hs,rfl⟩
  obtain ⟨U,hu,hRu⟩ := mem_image.mp he
  obtain ⟨ha,hb⟩ := Prod.mk.inj hRu
  let P (x : X) := ∃ y ∈ U, g y = f x ∧ r.role y = r.role x
  have h₀ : P (r.anchor S) := ⟨_,r.anchor_mem _ hu,ha,r.anchor_eq _ hu _ hs hb⟩
  have hmove : ∀ ⦃i j⦄, (i,j) ∈ T → P i → P j := by
    rintro a b hab ⟨u,hup,hu',hv'⟩
    have hh : ((f a,f b),c (r.role b)) ∈ moves r c T g := by
      rw [←hm]; exact mem_image.mpr ⟨(a,b),hab,rfl⟩
    obtain ⟨⟨w,z⟩,hwz,hw'⟩ := mem_image.mp hh
    obtain ⟨he,hc'⟩ := Prod.mk.inj hw'
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have ha := mem_both.mp (ht.1 hwz)
    have heq : w = u := hg (mem_ends.mpr ⟨_,ha⟩) ((mem_chunks.mp hu).2.1 hup)
      (h₁.trans hu'.symm)
    subst w
    have hs := role_adj r ha
    rw [hv'] at hs
    exact ⟨z,(mem_chunks.mp hu).2.2 _ hup _ ha,h₂,hc hs (role_adj r (mem_both.mp (ht.1 hab))) hc'⟩
  have hh (x) (hx : x ∈ S) : P x := (ht.2 _ hmove _ hs _ (r.anchor_mem _ hs) _ hx).mp h₀
  obtain ⟨u,hu',h₁,h₂⟩ := hh _ hi
  obtain ⟨v,hv',h₃,h₄⟩ := hh _ hj
  refine mem_relabel.mpr ⟨u,v,?_,h₁,h₃⟩
  rw [(r.role_map _ hu).2.2 _ hu' _ hv',h₂,h₄]
  exact ((r.role_map _ hs).2.2 _ hi _ hj).mp hij

def copies (E : Finset (X × X)) (H : Finset (Y × Y)) :=
  sel H.powerset (fun U => ∃ f : X → Y, Set.InjOn f ↑(ends E) ∧ relabel E f = U)

theorem mem_copies {E : Finset (X × X)} {H U : Finset (Y × Y)} :
    U ∈ copies E H ↔ U ⊆ H ∧ ∃ f : X → Y, Set.InjOn f ↑(ends E) ∧ relabel E f = U :=
  by simp [copies,mem_sel]

theorem copy_ends {E : Finset (X × X)} {H : Finset (Y × Y)}
    {f : X → Y} (h : relabel E f ⊆ H) :
    ∀ x ∈ ends E, f x ∈ ends H := by
  intro i hi
  obtain ⟨j,hj⟩ := mem_ends.mp hi
  rcases hj with hj|hj
  · exact (one_end (h (mem_relabel.mpr ⟨i,j,hj,rfl,rfl⟩))).1
  exact (one_end (h (mem_relabel.mpr ⟨j,i,hj,rfl,rfl⟩))).2

theorem image_count [Nonempty X] [DecidableEq Z] [Fintype Z] 
    {E : Finset (X × X)} {H : Finset (Y × Y)} {A : Finset (Finset X)}
    (ha : represents E A) {c : X → Z} (hc : localNames E c)
    {D R : ℕ} (hd : 0 < D) (hr : 0 < R)
    (hu : (ends H).card ≤ D*(ends E).card)
    (hh : (both H).card * Fintype.card Z ≤ D * (2*(ends E).card))
    (hw : ∀ a, (A.filter (fun S => (insidePairs E S).card = a)).card ≤ R^a) :
    (copies E H).card ≤ ((3*(2*D))^((ends E).card) * (2*R)^E.card) *
      (3*D)^(2*(ends E).card) := by
  obtain ⟨r⟩ := new_recoding ha
  obtain ⟨T,ht,hsize,ht'⟩ := spanning_forest E
  have ht₀ : spans T E := ⟨ht,ht'⟩
  let B := affordable (ends H ×ˢ A) (news E) (ends E).card E.card
  let C := smalls (both H ×ˢ (univ : Finset Z)) (2*(ends E).card)
  have hc' : C.card ≤ (3*D)^(2*(ends E).card) := smalls_bound _ hd
    (by rw [card_product,card_univ]; exact hh)
  have hb : B.card ≤ (3*(2*D))^((ends E).card) * (2*R)^E.card :=
    pair_words _ _ (fun S => (insidePairs E S).card) hr hd hu hw
  refine le_trans (b := (B ×ˢ C).card) ?_ ((card_product _ _).trans_le (Nat.mul_le_mul hb hc'))
  have rep (U : ↥(copies E H)) := (mem_copies.mp U.property).2
  choose f hf he using rep
  let code (U : ↥(copies E H)) := (roots r (f U),moves r c T (f U))
  have hmem (U : ↥(copies E H)) : code U ∈ B ×ˢ C := by
    have hsub : relabel E (f U) ⊆ H := by rw [he]; exact (mem_copies.mp U.property).1
    refine mem_product.mpr ⟨roots_afford r (hf U) (copy_ends hsub),mem_smalls.mpr
      ⟨?_,card_image_le.trans hsize⟩⟩
    intro e h
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h
    refine mem_product.mpr ⟨mem_both.mpr ?_,mem_univ _⟩
    rcases mem_both.mp (ht hij) with h|h
    · exact Or.inl (hsub (mem_relabel.mpr ⟨_,_,h,rfl,rfl⟩))
    exact Or.inr (hsub (mem_relabel.mpr ⟨_,_,h,rfl,rfl⟩))
  have hinj : Function.Injective (fun U => (⟨code U,hmem U⟩ : ↥(B ×ˢ C))) := by
    intro U U' h
    have hh : code U = code U' := congrArg Subtype.val h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    exact Subtype.ext ((he U).symm.trans ((Subset.antisymm
      (decode r ht₀ hc (hf U') h₁ h₂) (decode r ht₀ hc (hf U) h₁.symm h₂.symm)).trans (he U')))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
end Recode

section Repaint
variable {X I : Type} [Fintype X] [DecidableEq X]

theorem many_marks {n t : ℕ} (i : Fin n) (S : Finset X) :
    n^t * count (fun f : X → Fin n => t ≤ (sel S (fun x => f x = i)).card) ≤
      2^S.card * Fintype.card (X → Fin n) := by
  let T := S.powersetCard t
  let Q (U : T) (f : X → Fin n) := ∀ j ∈ U.val, f j = i
  have he : count (fun f : X → Fin n => t ≤ (sel S (fun x => f x = i)).card) ≤
      ∑ U, count (Q U) := by
    refine le_trans (count_le ?_) (count_union Q)
    intro f hf
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hf
    have hh : U ∈ T := mem_powersetCard.mpr ⟨fun _ h => (mem_sel.mp (hu h)).1,hc⟩
    exact ⟨⟨U,hh⟩,fun j hj => (mem_sel.mp (hu hj)).2⟩
  have h (U : T) : n^t * count (Q U) ≤ Fintype.card (X → Fin n) := by
    have ht := count_restrict (fun j => j = i) U.val
    have hh : hits (fun j => j = i) = {i} := by ext; simp [hit_mem]
    have hc : count (fun j => j = i) = 1 := by rw [count,hh,card_singleton]
    rw [hc,one_pow,one_mul,Fintype.card_fin] at ht
    refine (Nat.mul_le_mul_left _ ht).trans_eq ?_
    rw [←pow_add,←(mem_powersetCard.mp U.property).2,Nat.add_sub_of_le (card_le_univ U.val),
      Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun U _ => h U)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_coe,←card_powerset]
  exact Nat.mul_le_mul_right _ (card_le_card (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1))

theorem mark_avoid {n t e : ℕ} (i : Fin n) (B : Finset (Finset X))
    (h : ∀ S ∈ B, S.card ≤ 2*e)
    (hb : 4*B.card*2^(2*e) ≤ n^t) :
    4*count (fun f : X → Fin n => ∃ S ∈ B, t ≤ (sel S (fun x => f x = i)).card) ≤
      Fintype.card (X → Fin n) := by
  let Q (U : B) (f : X → Fin n) := t ≤ (sel U.val (fun x => f x = i)).card
  have he : count (fun f : X → Fin n => ∃ S ∈ B, t ≤ (sel S (fun x => f x = i)).card) ≤
      ∑ U, count (Q U) := by
    refine le_trans (count_le ?_) (count_union Q)
    rintro f ⟨S,hs,h⟩
    exact ⟨⟨S,hs⟩,h⟩
  have hs := sum_le_sum (s := univ) (fun U (_ : U ∈ (univ : Finset ↥B)) =>
    (many_marks (t := t) i U.val).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (h _ U.property))))
  rw [←mul_sum,sum_const,card_univ,smul_eq_mul,Fintype.card_coe] at hs
  have hn := Nat.zero_lt_of_lt i.isLt
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn t)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left _ he).trans hs)).trans ?_
  simp only [← mul_assoc]
  exact Nat.mul_le_mul_right _ hb

theorem draw_good {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (M : Ω → ℕ) (P : Ω → Prop) (a e : ℕ)
    (h : 2*a*(∑ f, M f) ≤ Fintype.card Ω * e)
    (hp : 4*count P ≤ Fintype.card Ω) :
    ∃ f, a*M f ≤ e ∧ ¬P f := by
  by_contra! h'
  let U := univ \ hits P
  have he : U.card + count P = Fintype.card Ω :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have h₀ : U.Nonempty := card_pos.mp (by have := Fintype.card_pos (α := Ω); omega)
  have h₁ := sum_lt_sum_of_nonempty h₀ (f := fun _ => e)
    (g := fun f => a*M f) (fun f hf => not_le.mp (fun h => (mem_sdiff.mp hf).2
      (hit_mem.mpr (h' _ h))))
  rw [sum_const,smul_eq_mul,←mul_sum] at h₁
  have h₂ := sum_le_sum_of_subset (f := M) (subset_univ U)
  have h₃ : Fintype.card Ω ≤ 2*U.card := by omega
  linarith only [h,h₁,Nat.mul_le_mul_right e h₃,Nat.mul_le_mul_left (2*a) h₂]

theorem paint_clean {n t e d a : ℕ} (i : Fin n)
    (B : Finset (Finset X)) (C : Finset I) (T : I → Finset X)
    (h : ∀ S ∈ B, S.card ≤ 2*e)
    (hb : 4*B.card*2^(2*e) ≤ n^t)
    (hc : 2*a*C.card ≤ 2^d * e)
    (ht : ∀ y ∈ C, n*d ≤ (T y).card) (hd : 0 < d) :
    ∃ Y P : Finset X, a*P.card ≤ e ∧ (∀ S ∈ B, (S ∩ Y).card < t) ∧
      ∀ y ∈ C, ∃ x ∈ T y, x ∈ Y ∪ P := by
  let A (f : X → Fin n) := sel C (fun y => ∀ x ∈ T y, f x ≠ i)
  have ha : 2^d*(∑ f, (A f).card) ≤ Fintype.card (X → Fin n) * C.card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      test_cost (Ω := X → Fin n) C (fun _ => 1)
        (fun f y => ∀ x ∈ T y, f x ≠ i) (2^d) (fun y hy => count_avoid i (T y) (ht y hy))
  have he : 2*a*(∑ f, (A f).card) ≤ Fintype.card (X → Fin n) * e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
    linarith only [Nat.mul_le_mul_left (2*a) ha,Nat.mul_le_mul_left (Fintype.card (X → Fin n)) hc]
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨f,hf,h'⟩ := draw_good _ _ _ _ he (mark_avoid i B h hb)
  obtain ⟨P,hP,hc⟩ := patch T (A f) (fun y hy => card_pos.mp
    ((Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) hd).trans_le (ht y (mem_sel.mp hy).1)))
    (fun _ => 1) (fun _ => le_rfl)
  let Y := sel univ (fun x => f x = i)
  have hh : P.card ≤ (A f).card := by simpa using hc
  refine ⟨Y,P,(Nat.mul_le_mul_left _ hh).trans hf,?_,?_⟩
  · intro S hs
    have hh : S ∩ Y = sel S (fun x => f x = i) := by ext; simp [mem_sel,Y]
    rw [hh]
    exact not_le.mp (fun h => h' ⟨S,hs,h⟩)
  intro y hy
  by_cases h : ∀ x ∈ T y, f x ≠ i
  · obtain ⟨x,hx,hx'⟩ := hP y (mem_sel.mpr ⟨hy,h⟩)
    exact ⟨x,hx,mem_union_right _ hx'⟩
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨x,hx,mem_union_left _ (mem_sel.mpr ⟨mem_univ _,hx'⟩)⟩
end Repaint

theorem mem_arcs {G : SimpleGraph V} {x y : V} :
    (x,y) ∈ arcs G ↔ G.Adj x y := by simp [arcs,mem_sel]

theorem arcs_card (G : SimpleGraph V) : (arcs G).card = 2*G.edgeSet.ncard := by
  have hh (i : V) :
      ((arcs G).filter (fun e => e.1 = i)).card = val G i := by
    rw [val_eq,← card_neighborFinset_eq_degree]
    have he : (arcs G).filter (fun e => e.1 = i) =
        (G.neighborFinset i).image (fun j => (i,j)) := by
      ext ⟨x,y⟩
      simp [mem_arcs,mem_neighborFinset]
      grind
    rw [he,card_image_of_injective]
    exact fun _ _ h => congrArg Prod.snd h
  rw [← total]
  exact (card_eq_sum_card_fiberwise (f := fun i : V × V => i.1) (s := arcs G) (t := univ)
    (fun _ _ => mem_univ _)).trans (sum_congr rfl fun i _ => hh i)

theorem arcs_ends (G : SimpleGraph V) : ends (arcs G) = active G := by
  ext i; simp [mem_ends,join_arcs,mem_active,mem_support]

theorem arcs_both (G : SimpleGraph V) : both (arcs G) = arcs G := by
  ext ⟨i,j⟩; rw [mem_both,join_arcs,mem_arcs]

def Orient (G : SimpleGraph V) (E : Finset (V × V)) :=
  (∀ ⦃i j⦄, joinPair E i j ↔ G.Adj i j) ∧ E.card = G.edgeSet.ncard

theorem Orient.both_eq {G : SimpleGraph V} {E : Finset (V × V)} (h : Orient G E) :
    both E = arcs G := by
  ext ⟨i,j⟩; rw [mem_both,h.1,mem_arcs]

theorem Orient.ends_eq {G : SimpleGraph V} {E : Finset (V × V)} (h : Orient G E) :
    ends E = active G := by
  ext i; rw [mem_ends,mem_active,mem_support]
  exact exists_congr fun j => @h.1 i j

theorem Orient.labels {G : SimpleGraph V} {E : Finset (V × V)} (h : Orient G E)
    {D : ℕ} (hh : ∀ i ∈ G.support, val G i ≤ D) :
    ∃ c : V → Fin (D*D+1), localNames E c := by
  have hv (i : V) : val G i ≤ D := by
    by_contra! h
    have hm : i ∈ G.support := (G.degree_pos_iff_mem_support _).mp
      (by rw [←val_eq]; omega)
    exact not_le.mpr h (hh i hm)
  obtain ⟨c,hc⟩ := neighbor_labels G _ hv
  exact ⟨c,fun _ _ _ a b => hc _ ((mem_neighborFinset _ _ _).mpr (h.1.mp a))
    ((mem_neighborFinset _ _ _).mpr (h.1.mp b))⟩

theorem orient_any (G : SimpleGraph V) : ∃ E, Orient G E := by
  let l := Fintype.equivFin V
  let E := sel (arcs G) (fun e => l e.1 < l e.2)
  have he : ∀ ⦃i j⦄, joinPair E i j ↔ G.Adj i j := by
    intro i j
    simp only [joinPair,E,mem_sel,mem_arcs,adj_comm (G := G) j i]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (lt_or_gt_of_ne (l.injective.ne h.ne)).imp (fun h' => ⟨h,h'⟩) (fun h' => ⟨h,h'⟩)⟩
  have hd : Disjoint E (E.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact not_lt_of_ge (mem_sel.mp hi).2.le (mem_sel.mp ha).2
  have hs : both E = arcs G := by ext ⟨i,j⟩; rw [mem_both,he,mem_arcs]
  have hc := congrArg Finset.card hs
  rw [both,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,arcs_card] at hc
  exact ⟨E,he,by omega⟩

/- The common obstruction: an arc set hitting every copy must occupy
at least e(G) arcs on some copy. The two orientations may be counted separately. -/
section RepaintHost
variable [Fintype W]

def realizations (G : SimpleGraph V) (F : SimpleGraph W) := copies (arcs G) (arcs F)
def picture {G : SimpleGraph V} {F : SimpleGraph W} (f : G.Copy F) := relabel (arcs G) (⇑f)

theorem picture_mem {G : SimpleGraph V} {F : SimpleGraph W} (f : G.Copy F) :
    picture f ∈ realizations G F := by
  refine mem_copies.mpr ⟨?_,f,f.injective.injOn,rfl⟩
  intro i hi
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hi
  exact mem_arcs.mpr (f.toHom.map_adj (mem_arcs.mp hab))

theorem realization_card {G : SimpleGraph V} {F : SimpleGraph W}
    {U : Finset (W × W)} (h : U ∈ realizations G F) :
    U.card = 2*G.edgeSet.ncard := by
  obtain ⟨_,f,hf,rfl⟩ := mem_copies.mp h
  refine (card_image_of_injOn ?_).trans (arcs_card G)
  intro i hi j hj h
  have ha := one_end (show (i.1,i.2) ∈ arcs G from hi)
  have hb := one_end (show (j.1,j.2) ∈ arcs G from hj)
  exact Prod.ext (hf ha.1 hb.1 (congrArg Prod.fst h)) (hf ha.2 hb.2 (congrArg Prod.snd h))

theorem realization_image {G : SimpleGraph V} {E : Finset (V × V)} (h : Orient G E)
    (F : SimpleGraph W) :
    (realizations G F).card ≤ (copies E (arcs F)).card := by
  suffices hh : realizations G F ⊆ (copies E (arcs F)).image both from
    (card_le_card hh).trans card_image_le
  intro U hu
  obtain ⟨hsub,f,hf,rfl⟩ := mem_copies.mp hu
  have eh : relabel E f ∈ copies E (arcs F) := by
    refine mem_copies.mpr ⟨?_,f,?_,rfl⟩
    · exact fun _ hi => hsub (image_mono (fun e : V × V => (f e.1,f e.2)) (show E ⊆ arcs G from by rw [← h.both_eq]; exact subset_union_left) hi)
    rwa [h.ends_eq,←arcs_ends]
  refine mem_image.mpr ⟨_,eh,?_⟩
  ext ⟨i,j⟩
  simp only [mem_both,joinPair,mem_relabel,mem_arcs]
  constructor
  · rintro (⟨a,b,ha,rfl,rfl⟩|⟨a,b,ha,rfl,rfl⟩)
    · exact ⟨_,_,h.1.mp (Or.inl ha),rfl,rfl⟩
    exact ⟨_,_,h.1.mp (Or.inr ha),rfl,rfl⟩
  rintro ⟨a,b,ha,rfl,rfl⟩
  exact (h.1.mpr ha).imp (fun h => ⟨a,b,h,rfl,rfl⟩) (fun h => ⟨b,a,h,rfl,rfl⟩)

def must (G : SimpleGraph V) (F : SimpleGraph W) (C : Finset (W × W)) :=
  ∀ f : G.Copy F, ∃ e ∈ picture f, e ∈ C

theorem must_many {G : SimpleGraph V} {F : SimpleGraph W}
    (h : Hosts F G) {C : Finset (W × W)} (hc : must G F C) :
    ∃ f : G.Copy F, G.edgeSet.ncard ≤ (picture f ∩ C).card := by
  let R : SimpleGraph W := {
    Adj := fun i j => F.Adj i j ∧ ¬joinPair C i j
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun h' => h.2 (flip_join h')⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hr : R ≤ F := fun _ _ h => h.1
  rcases h R hr with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · obtain ⟨e,he,hc⟩ := hc ((SimpleGraph.Copy.ofLE R F hr).comp f)
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he
    exact ((f.toHom.map_adj (mem_arcs.mp hij)).2 (Or.inl hc)).elim
  let g := (SimpleGraph.Copy.ofLE (F \ R) F sdiff_le).comp f
  let B := picture g ∩ C
  have he : picture g ⊆ both B := by
    intro e he
    have hh := he
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he
    obtain ⟨hu,hn⟩ := (sdiff_adj _ _ _ _).mp (f.toHom.map_adj (mem_arcs.mp hij))
    have hj : joinPair C (g i) (g j) := by_contradiction (fun h => hn ⟨hu,h⟩)
    refine mem_both.mpr ?_
    rcases hj with hj|hj
    · exact Or.inl (mem_inter.mpr ⟨hh,hj⟩)
    exact Or.inr (mem_inter.mpr ⟨mem_relabel.mpr
      ⟨j,i,mem_arcs.mpr (mem_arcs.mp hij).symm,rfl,rfl⟩,hj⟩)
  have ht := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [realization_card (picture_mem g)] at ht
  exact ⟨g,by change G.edgeSet.ncard ≤ B.card; omega⟩

theorem capacity_add {X : Type} [DecidableEq X] (S A B : Finset X) :
    (S ∩ (A ∪ B)).card ≤ (S ∩ A).card + (S ∩ B).card := by
  rw [inter_union_distrib_left]
  exact card_union_le _ _

theorem no_budget {G : SimpleGraph V} {F : SimpleGraph W}
    (h : Hosts F G) {C : Finset (W × W)} (hc : must G F C)
    (hh : ∀ f : G.Copy F, (picture f ∩ C).card < G.edgeSet.ncard) : False := by
  obtain ⟨f,hf⟩ := must_many h hc
  exact not_lt.mpr hf (hh f)

theorem obstruction {I : Type} {G : SimpleGraph V} {F : SimpleGraph W} (h : Hosts F G)
    (C : Finset (W × W)) (A : Finset I) (T : I → Finset (W × W))
    {n d a t : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hc : 2*a*A.card ≤ 2^d * G.edgeSet.ncard)
    (ht : ∀ i ∈ A, n*d ≤ (T i).card)
    (hcover : ∀ f : G.Copy F, (∃ i ∈ picture f, i ∈ C) ∨ ∃ i ∈ A, T i ⊆ picture f)
    (hcost : ∀ f : G.Copy F, (picture f ∩ C).card + G.edgeSet.ncard/a + t ≤ G.edgeSet.ncard)
    (ha : 0 < a) :
    n^t < 4*(realizations G F).card*2^(2*G.edgeSet.ncard) := by
  by_contra! h'
  obtain ⟨Y,P,hp,hy,h₀⟩ := paint_clean (⟨0,hn⟩ : Fin n) (realizations G F) A T
    (fun _ hs => (realization_card hs).le) h' hc ht hd
  have hm : must G F (C ∪ (Y ∪ P)) := by
    intro f
    rcases hcover f with ⟨i,hi,h'⟩|⟨i,hi,h'⟩
    · exact ⟨i,hi,mem_union_left _ h'⟩
    obtain ⟨x,hx,hx'⟩ := h₀ i hi
    exact ⟨x,h' hx,mem_union_right _ hx'⟩
  apply no_budget h hm
  intro f
  have h₁ := capacity_add (picture f) C (Y ∪ P)
  have h₂ := capacity_add (picture f) Y P
  have h₃ : (picture f ∩ P).card ≤ G.edgeSet.ncard/a :=
    (card_le_card inter_subset_right).trans ((Nat.le_div_iff_mul_le ha).mpr ((mul_comm _ _).trans_le hp))
  have h₄ := hy _ (picture_mem f)
  have h₅ := hcost f
  omega
end RepaintHost

theorem exp_margin {q n L e R j t : ℕ} (hn : 0 < n)
    (hn' : n ≤ 2^L) (hr : 256*R ≤ n) (he : 0 < e)
    (ht : e ≤ t + j) (hj : L*j ≤ 2*e) (hq : q ≤ (4*R)^e) :
    4*q*2^(2*e) ≤ n^t := by
  have hh : n^j ≤ 2^(2*e) := (Nat.pow_le_pow_left hn' j).trans
    ((pow_mul 2 L j).symm.trans_le (Nat.pow_le_pow_right (by decide) hj))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn j)
  calc
    _ ≤ 4^e*(4*R)^e*2^(2*e)*2^(2*e) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow he.ne' _) hq)) hh
    _ = (256*R)^e := by rw [pow_mul,←mul_pow,←mul_pow,←mul_pow]; congr 1; ring
    _ ≤ n^e := Nat.pow_le_pow_left hr _
    _ ≤ n^t*n^j := by rw [←pow_add]; exact Nat.pow_le_pow_right hn ht

theorem val_cap {G : SimpleGraph V} {P : ℕ} (h : ∀ i ∈ G.support, val G i ≤ P) :
    G.edgeSet.ncard ≤ P * (active G).card := by
  refine (cover_bound G (active G) (fun _ _ h => Or.inl (mem_active.mpr
    ((mem_support _).mpr ⟨_,h⟩)))).trans ?_
  refine (sum_le_sum (fun i hi => h i (mem_active.mp hi))).trans_eq ?_
  rw [sum_const,smul_eq_mul,mul_comm]

theorem image_estimate [Fintype W] [Nonempty V] {G : SimpleGraph V} {F : SimpleGraph W}
    {E : Finset (V × V)} {A : Finset (Finset V)} (o : Orient G E)
    (ha : represents E A) {q R : ℕ} (hq : 64 ≤ q) (hr : 0 < R)
    (hmax : ∀ i ∈ G.support, val G i ≤ q^210)
    (hm : F.edgeSet.ncard ≤ q^4 * G.edgeSet.ncard)
    (hk : (q^1926)^((active G).card) ≤ 2^G.edgeSet.ncard)
    (hw : ∀ a, (A.filter (fun S => (insidePairs E S).card = a)).card ≤ R^a) :
    (realizations G F).card ≤ (4*R)^G.edgeSet.ncard := by
  obtain ⟨c,hc⟩ := o.labels hmax
  have hp : 0 < q := by omega
  have hs : 2*F.edgeSet.ncard ≤ q^215*(ends E).card := by
    rw [o.ends_eq]
    refine (Nat.mul_le_mul (by omega : 2 ≤ q) (hm.trans (Nat.mul_le_mul_left _ (val_cap hmax)))).trans ?_
    rw [←mul_assoc (q^4),←mul_assoc q,←pow_add,←pow_succ']
  have hu : (ends (arcs F)).card ≤ q^640*(ends E).card := by
    rw [arcs_ends]
    exact (active_bound F).trans (hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))))
  have hh : (both (arcs F)).card * Fintype.card (Fin (q^210*q^210+1)) ≤
      q^640 * (2*(ends E).card) := by
    rw [arcs_both,arcs_card,Fintype.card_fin]
    have h₀ : q^210*q^210+1 ≤ q^421 := by
      rw [←pow_add,show 210+210 = 420 from rfl,pow_succ q 420]
      have := pow_pos hp 420
      have := Nat.mul_le_mul_left (q^420) (by omega : 2 ≤ q)
      omega
    refine (Nat.mul_le_mul hs h₀).trans ?_
    rw [mul_right_comm (q^215),←pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (by decide)) (by omega)
  refine (realization_image o F).trans ((image_count ha hc (pow_pos hp _) hr hu hh hw).trans ?_)
  rw [o.ends_eq,o.2,mul_right_comm,pow_mul,←mul_pow]
  have he : 3*(2*q^640)*(3*q^640)^2 ≤ q^1926 := by
    have h₀ : 3*(2*q^640) ≤ q^641 := by 
      rw [←mul_assoc,pow_succ' q 640]; exact Nat.mul_le_mul_right _ (by omega)
    have h₁ : 3*q^640 ≤ q^641 := by 
      rw [pow_succ' q 640]; exact Nat.mul_le_mul_right _ (by omega)
    refine (Nat.mul_le_mul h₀ (Nat.pow_le_pow_left h₁ 2)).trans ?_
    rw [←pow_mul,←pow_add]; exact Nat.pow_le_pow_right hp (by decide)
  refine (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left he _).trans hk)).trans_eq ?_
  rw [←mul_pow,←mul_assoc]

  rfl

omit [Fintype V] in
theorem span_profile {E : Finset (V × V)} {S : Finset V} (hs : S ∈ chunks E) :
    0 < S.card ∧ S.card ≤ 2*(insidePairs E S).card := by
  have hc := mem_chunks.mp hs
  have he : S ⊆ ends (insidePairs E S) := by
    intro i hi
    obtain ⟨j,hj⟩ := mem_ends.mp (hc.2.1 hi)
    have h := hc.2.2 i hi j hj
    exact mem_ends.mpr ⟨j,hj.imp (fun e => mem_inter.mpr ⟨e,mem_product.mpr ⟨hi,h⟩⟩)
      (fun e => mem_inter.mpr ⟨e,mem_product.mpr ⟨h,hi⟩⟩)⟩
  refine ⟨card_pos.mpr (linked_nonempty hc.1),(card_le_card he).trans ?_⟩
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def varied (E : Finset (V × V)) (R : ℕ) :=
  ∃ (A : Finset (Finset V)) (k a : ℕ), distinctChunks E A ∧
    (∀ S ∈ A, S.card = k ∧ (insidePairs E S).card = a) ∧ R^a < A.card

omit [Fintype V] in
theorem scarce {E : Finset (V × V)} {A : Finset (Finset V)} {R : ℕ}
    (ha : distinctChunks E A) (h : ¬varied E R) (a : ℕ) :
    (A.filter (fun S => (insidePairs E S).card = a)).card ≤ (2*R)^a := by
  let B (k : ℕ) := sel A (fun S => S.card = k ∧ (insidePairs E S).card = a)
  have he (k : ℕ) : (B k).card ≤ R^a := by
    have hh : distinctChunks E (B k) := ⟨fun _ h => ha.1 (mem_sel.mp h).1,
      fun _ h _ h' => ha.2 _ (mem_sel.mp h).1 _ (mem_sel.mp h').1⟩
    exact le_of_not_gt (fun h' => h ⟨B k,k,a,hh,fun _ h => (mem_sel.mp h).2,h'⟩)
  have hs : A.filter (fun S => (insidePairs E S).card = a) ⊆
      (range (2*a)).biUnion (fun i => B (i+1)) := by
    intro S h
    obtain ⟨hs,hc⟩ := mem_filter.mp h
    have hh := span_profile (ha.1 hs)
    exact mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),mem_sel.mpr ⟨hs,by omega,hc⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => he (i+1))).trans ?_))
  rw [sum_const,card_range,smul_eq_mul,mul_pow]
  apply Nat.mul_le_mul_right
  cases a with
  | zero => simp
  | succ a =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := a)
    omega

def Fits (q : ℕ) (G : SimpleGraph V) :=
  (∀ i ∈ G.support, val G i ≤ q^210) ∧
  (q^1926)^((active G).card) ≤ 2^G.edgeSet.ncard ∧ 0 < G.edgeSet.ncard

theorem wide [Fintype W] [Nonempty V] {I : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    {E : Finset (V × V)} {q R d : ℕ} (hq : 64 ≤ q)
    (hr : 0 < R) (hR : 512*R ≤ q) (hd : 0 < d)
    (o : Orient G E) (hg : Fits q G) (h : Hosts F G)
    (hm : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard)
    (C : Finset (W × W)) (A : Finset I) (T : I → Finset (W × W))
    (hc : 2*lg q*A.card ≤ 2^d * G.edgeSet.ncard)
    (ht : ∀ i ∈ A, 512*R*d ≤ (T i).card)
    (hcover : ∀ f : G.Copy F, (∃ i ∈ picture f, i ∈ C) ∨ ∃ i ∈ A, T i ⊆ picture f)
    (hcost : ∀ f : G.Copy F, lg q*(picture f ∩ C).card ≤ G.edgeSet.ncard) :
    varied E R := by
  by_contra hn
  have hl : 2 ≤ lg q := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by simpa using
    (by omega : 2^(1:ℕ) ≤ q)))
  let e := G.edgeSet.ncard
  let j := e/lg q
  let t := e - 2*j
  have hdv : lg q * j ≤ e := Nat.mul_div_le _ _
  have hh : 2*j ≤ e := (Nat.mul_le_mul_right j hl).trans hdv
  have hp : 0 < lg q := by omega
  have hcost' (f : G.Copy F) : (picture f ∩ C).card + e/lg q + t ≤ e := by
    have hc : (picture f ∩ C).card ≤ j :=
      (Nat.le_div_iff_mul_le hp).mpr ((mul_comm _ _).trans_le (hcost f))
    unfold t
    change (picture f ∩ C).card + j + _ ≤ _
    omega
  obtain ⟨B,hb,hd'⟩ := representatives E
  have he := image_estimate o hb hq (by positivity : 0 < 2*R) hg.1 hm hg.2.1 (scarce hd' hn)
  have h₀ := obstruction h C A T (by positivity : 0 < 512*R) hd hc ht hcover hcost' hp
  have hk : 512*R ≤ 2^lg q :=
    hR.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  exact not_le.mpr h₀ (exp_margin (j := 2*j) (by positivity) hk (by omega) hg.2.2
    (by change e ≤ e - 2*j + _; omega)
    (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hdv) he)

theorem fits_of_min {q C : ℕ} {G : SimpleGraph V} (hp : 0 < C)
    (hmin : ∀ i ∈ G.support, q ≤ C*val G i) (hmax : ∀ i ∈ G.support, val G i ≤ q^210)
    (he : 0 < G.edgeSet.ncard) (hq : q^1926 ≤ 2^(q/(2*C))) : Fits q G := by
  have hh : q*(active G).card ≤ C*(2*G.edgeSet.ncard) := by
    have h₀ := sum_le_sum (s := active G) (fun i hi => hmin i (mem_active.mp hi))
    rw [sum_const,smul_eq_mul,mul_comm,←mul_sum] at h₀
    exact h₀.trans (Nat.mul_le_mul_left _ (val_total_le _ _))
  refine ⟨hmax,(Nat.pow_le_pow_left hq _).trans ?_,he⟩
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans
    (hh.trans_eq (by ring))

section ClipHost
variable [Fintype W]

def bars (F : SimpleGraph W) (D : ℕ) := sel (arcs F) (fun i => D < val F i.1)
def cheap (F : SimpleGraph W) (D : ℕ) := interior F (fun i => val F i ≤ D)
theorem cheap_max (F : SimpleGraph W) (D : ℕ) (i : W) : val (cheap F D) i ≤ D := by
  by_cases hi : val F i ≤ D
  · exact (val_mono (interior_le _ _) _).trans hi
  rw [val_eq]
  by_contra! h
  obtain ⟨j,hj⟩ := (mem_support _).mp
    (((cheap F D).degree_pos_iff_mem_support _).mp (Nat.zero_le D |>.trans_lt h))
  exact hi hj.2.1

theorem bars_cost {G : SimpleGraph V} {F : SimpleGraph W} {P : ℕ}
    (hmax : ∀ i ∈ G.support, val G i ≤ P) (D : ℕ) (f : G.Copy F) :
    D*(picture f ∩ bars F D).card ≤ P*(2*F.edgeSet.ncard) := by
  let U := sel univ (fun i => D < val F (f i))
  let A := U ∩ active G
  have hh : D*A.card ≤ 2*F.edgeSet.ncard :=
    (Nat.mul_le_mul_left D (card_le_card inter_subset_left)).trans (expensive F f f.injective D)
  let T (i : V) := (G.neighborFinset i).image (fun j => (f i,f j))
  have he : picture f ∩ bars F D ⊆ A.biUnion T := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h₁
    have ha := mem_arcs.mp hij
    exact mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨mem_sel.mpr ⟨mem_univ _,(mem_sel.mp h₂).2⟩,
      mem_active.mpr ((mem_support _).mpr ⟨_,ha⟩)⟩,
      mem_image.mpr ⟨j,(mem_neighborFinset _ _ _).mpr ha,rfl⟩⟩
  have ht (i) (hi : i ∈ A) : (T i).card ≤ P := by
    refine card_image_le.trans ?_
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact hmax _ (mem_active.mp (mem_inter.mp hi).2)
  have hc := (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum ht))
  rw [sum_const,smul_eq_mul] at hc
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [←mul_assoc,mul_comm _ P]
  exact Nat.mul_le_mul_left _ hh

theorem picture_link {G : SimpleGraph V} {F : SimpleGraph W} {D : ℕ}
    (f : G.Copy F) (h : ¬∃ i ∈ picture f, i ∈ bars F D) :
    ∀ ⦃i j⦄, G.Adj i j → (cheap F D).Adj (f i) (f j) := by
  have h' {i j} (ha : G.Adj i j) : val F (f i) ≤ D := by
    exact le_of_not_gt (fun h₁ => h ⟨(f i,f j),mem_relabel.mpr ⟨i,j,mem_arcs.mpr ha,rfl,rfl⟩,
      mem_sel.mpr ⟨mem_arcs.mpr (f.toHom.map_adj ha),h₁⟩⟩)
  exact fun _ _ h => ⟨f.toHom.map_adj h,h' h,h' h.symm⟩

theorem bounded_bars {G : SimpleGraph V} {F : SimpleGraph W} {q : ℕ}
    (hq : 64 ≤ q) (hg : Fits q G) (hm : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard)
    (f : G.Copy F) :
    q^2 * (picture f ∩ bars F (q^256)).card ≤ G.edgeSet.ncard := by
  have hp : 0 < q := by omega
  have h₁ := (bars_cost hg.1 (q^256) f).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 2 ≤ q) hm))
  rw [←mul_assoc q,←mul_assoc (q^210),←pow_succ',←pow_add] at h₁
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 254)
  rw [←mul_assoc,←pow_add]
  exact h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide)))
end ClipHost

theorem both_inside {E : Finset (V × V)} {G : SimpleGraph V} (o : Orient G E)
    (S : Finset V) : both (insidePairs E S) = part G S := by
  ext ⟨i,j⟩
  rw [mem_both,mem_part,←o.1]
  simp only [joinPair,insidePairs,mem_inter,mem_product]
  tauto

theorem chunk_volume {E : Finset (V × V)} {G : SimpleGraph V}
    {C q : ℕ} (o : Orient G E) (hmin : ∀ i ∈ G.support, q ≤ C*val G i)
    {S : Finset V} (hs : S ∈ chunks E) :
    q*S.card ≤ 2*C*(insidePairs E S).card := by
  have h := mem_chunks.mp hs
  have he (i) (hi : i ∈ S) : ((part G S).filter (fun e => e.1 = i)).card = val G i := by
    rw [val_eq,←card_neighborFinset_eq_degree]
    have hh : (part G S).filter (fun e => e.1 = i) =
        (G.neighborFinset i).image (fun j => (i,j)) := by
      ext ⟨x,y⟩
      simp [mem_part,mem_neighborFinset]
      have ha (hy : G.Adj i y) := h.2.2 _ hi _ (o.1.mpr hy)
      grind
    rw [hh,card_image_of_injective]
    exact fun _ _ he => congrArg Prod.snd he
  have eq : (part G S).card = ∑ i ∈ S, val G i :=
    (card_eq_sum_card_fiberwise (f := fun i : V × V => i.1) (s := part G S) (t := S)
      (fun _ h => (mem_part.mp h).2.1)).trans (sum_congr rfl he)
  have hh := sum_le_sum (s := S) (fun i hi =>
    hmin i (mem_active.mp (by rw [←o.ends_eq]; exact h.2.1 hi)))
  rw [sum_const,smul_eq_mul,mul_comm,←mul_sum,←eq,←both_inside o] at hh
  have h₂ : (both (insidePairs E S)).card ≤ (insidePairs E S).card + (insidePairs E S).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  exact hh.trans ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))

section HostTests
variable [Fintype W]

theorem restricted_codes {G : SimpleGraph V} (F : SimpleGraph W) {D : ℕ} (hd : 0 < D)
    {S : Finset V} (hl : linked (arcs G) S) (hsub : S ⊆ active G) :
    ∃ A : Finset (V → W), A.card ≤ 2*F.edgeSet.ncard * D^S.card ∧
    (∀ g ∈ A, Set.InjOn g ↑S ∧ ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (cheap F D).Adj (g i) (g j)) ∧
    ∀ f : G.Copy F, (∃ i ∈ picture f, i ∈ bars F D) ∨ ∃ g ∈ A, ∀ i ∈ S, g i = f i := by
  let N (i : W) := (cheap F D).neighborFinset i
  have hn (i) : (N i).card ≤ D := by
    unfold N
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact cheap_max _ _ _
  obtain ⟨B,hb,hb'⟩ := linked_code hl (active F) N D hd hn
  let P (g : V → W) := Set.InjOn g ↑S ∧
    ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (cheap F D).Adj (g i) (g j)
  refine ⟨sel B P,(card_le_card (show sel B P ⊆ B from
    fun _ h => (mem_sel.mp h).1)).trans (hb.trans (Nat.mul_le_mul_right _ (active_bound F))),
    fun _ h => (mem_sel.mp h).2,?_⟩
  intro f
  by_cases h : ∃ i ∈ picture f, i ∈ bars F D
  · exact Or.inl h
  have hh := picture_link f h
  have he (i) (hi : i ∈ S) : f i ∈ active F := by
    obtain ⟨j,hj⟩ := (mem_support G).mp (mem_active.mp (hsub hi))
    exact mem_active.mpr ((mem_support F).mpr ⟨_,f.toHom.map_adj hj⟩)
  obtain ⟨g,hg,he⟩ := hb' f he
    (fun _ _ _ _ h => (mem_neighborFinset _ _ _).mpr (hh (join_arcs.mp h)))
  refine Or.inr ⟨g,mem_sel.mpr ⟨hg,?_,?_⟩,he⟩
  · intro i hi j hj h'
    rw [he _ hi,he _ hj] at h'
    exact f.injective h'
  intro i hi j hj ha
  rw [he _ hi,he _ hj]
  exact hh ha

omit [Fintype W] in
theorem tests_card {G : SimpleGraph V} {S : Finset V} {g : V → W}
    (h : Set.InjOn g ↑S) :
    (relabel (part G S) g).card = (part G S).card := by
  apply card_image_of_injOn
  intro i hi j hj h'
  obtain ⟨_,h₁,h₂⟩ := mem_part.mp hi
  obtain ⟨_,h₃,h₄⟩ := mem_part.mp hj
  exact Prod.ext (h h₁ h₃ (congrArg Prod.fst h')) (h h₂ h₄ (congrArg Prod.snd h'))

omit [Fintype W] in
theorem tests_sub {G : SimpleGraph V} {F : SimpleGraph W} {S : Finset V}
    {f : G.Copy F} {g : V → W} (h : ∀ i ∈ S, g i = f i) :
    relabel (part G S) g ⊆ picture f := by
  intro e he
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hb,hc⟩ := mem_part.mp hij
  exact mem_relabel.mpr ⟨i,j,mem_arcs.mpr ha,(h _ hb).symm,(h _ hc).symm⟩

theorem lg_of (q : ℕ) (hq : 1 ≤ q) : lg q ≤ q := Nat.log_lt_self _ (by omega)

theorem code_slack {q k N e : ℕ} (hq : 64 ≤ q) (hk : 0 < k)
    (h : N ≤ 2*(q^4*e)*(q^256)^k) :
    2*q^4*N ≤ 2^(512*lg q*k)*e := by
  have hp : 0 < q := by omega
  have h₀ : 2*q^4*(2*(q^4*e)*(q^256)^k) ≤ (q^512)^k*e := by
    calc
      _ = 4*(q^4*q^4)*(q^256)^k*e := by rw [show 4 = 2*2 from rfl]; ac_rfl
      _ ≤ q*(q^4*q^4)*(q^256)^k*e := by gcongr; omega
      _ ≤ _ := by
        rw [←pow_add,←pow_succ',←pow_mul,←pow_add,←pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))
  refine (Nat.mul_le_mul_left _ h).trans (h₀.trans ?_)
  rw [mul_comm 512,pow_mul,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le _) _)

theorem variety_basic [Nonempty V] {G : SimpleGraph V} {F : SimpleGraph W}
    {E : Finset (V × V)} {q C R : ℕ} (hq : 64 ≤ q) (hr : 0 < R) (hp : 1 ≤ C)
    (hR : 524288*C*R*lg q ≤ q)
    (o : Orient G E) (hg : Fits q G) (hmin : ∀ i ∈ G.support, q ≤ C*val G i)
    (h : Hosts F G) (hm : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard) :
    varied E R := by
  have hh : 0 < (ends E).card := by
    rw [o.ends_eq]
    by_contra! h
    have he := val_cap hg.1
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    exact not_le.mpr hg.2.2 he
  obtain ⟨i,hi⟩ := card_pos.mp hh
  obtain ⟨S,hs,_⟩ := chunk_of_mem hi
  have hs' := mem_chunks.mp hs
  have hl : linked (arcs G) S := by
    intro P h₁ h₂
    exact hs'.1 _ h₁ (fun _ _ _ hi hj he => h₂ _ _ _ hi hj (join_arcs.mpr (o.1.mp he)))
  have hsub := hs'.2.1
  rw [o.ends_eq] at hsub
  have hq' : 0 < q := by omega
  have hc := (span_profile hs).1
  have hg' : 0 < lg q := Nat.succ_pos _
  obtain ⟨A,ha,hg₀,hc'⟩ := restricted_codes F (D := q^256) (by positivity) hl hsub
  have hd : 0 < 512*lg q*S.card := by positivity
  have h₀ : 512*R ≤ q := by
    have := Nat.mul_le_mul_right (R*lg q) hp
    have := Nat.mul_le_mul_left R hg'
    nlinarith only [hR,‹1*(R*lg q) ≤ C*(R*lg q)›,this,Nat.zero_le R]
  have he : 2*lg q*A.card ≤ 2^(512*lg q*S.card)*G.edgeSet.ncard := by
    have h₁ := code_slack hq hc (ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)))
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      ((lg_of q (by omega)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)))) h₁
  refine wide hq hr h₀ hd o hg h hm (bars F (q^256)) A (fun g => relabel (part G S) g)
    he ?_ ?_ ?_
  · intro g hg
    rw [tests_card (hg₀ _ hg).1]
    have hsub : insidePairs E S ⊆ part G S := by rw [←both_inside o]; exact subset_union_left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
    have h₁ := (chunk_volume o hmin hs).trans (Nat.mul_le_mul_left _ (card_le_card hsub))
    linarith only [Nat.mul_le_mul_right S.card hR,h₁]
  · intro f
    exact (hc' f).imp_right (fun ⟨g,hg,hg'⟩ => ⟨_,hg,tests_sub hg'⟩)
  intro f
  exact (Nat.mul_le_mul_right _ ((lg_of q (by omega)).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans (bounded_bars hq hg hm f)
end HostTests

theorem packed_mark {X I : Type} [Fintype X] [DecidableEq X]
    {n d e : ℕ} (hn : 0 < n) (hd : 0 < d) (A : Finset I) (T : I → Finset X)
    (U : Finset X) (he : 8*U.card ≤ n*e)
    (hc : 8*A.card ≤ 2^d*e) (ht : ∀ b ∈ A, n*d ≤ (T b).card) :
    ∃ B : Finset X, (∀ b ∈ A, ∃ x ∈ T b, x ∈ B) ∧ 4*(U ∩ B).card ≤ e := by
  let w (i : X) := if i ∈ U then 1 else 0
  have hw (i) : w i ≤ 1 := by unfold w; split <;> omega
  obtain ⟨B,hb,hc'⟩ := weighted_mark (⟨0,hn⟩ : Fin n) A T w hw ht hd
  have h₀ (S : Finset X) : ∑ i ∈ S, w i = (U ∩ S).card := by
    unfold w
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    exact congrArg Finset.card (by ext; simp [and_comm])
  rw [h₀,h₀,inter_univ,mul_one] at hc'
  refine ⟨B,hb,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*2^d by positivity)
  linarith only [hc',Nat.mul_le_mul_left n hc,Nat.mul_le_mul_left (2^d) he]

theorem hereditary [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    {q M : ℕ} (hq : 64 ≤ q) (hm₁ : 0 < M) (hm₂ : M ≤ q) 
    (hg : Fits q G) (h : Hosts F G) (hm : F.edgeSet.ncard ≤ M*q*G.edgeSet.ncard)
    (U : Finset V) :
    (part G U).card ≤ 16*M*q*(512*lg q)*U.card := by
  by_contra! hbad
  obtain ⟨S,_,hs⟩ := minimalPart_exists hbad
  have hc := Nat.zero_le _ |>.trans_lt (minimalPart_size hs)
  have hq' : 0 < q := by omega
  have h₀ : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard := hm.trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right q hm₂).trans (by rw [←sq]; exact Nat.pow_le_pow_right hq' (by decide))))
  obtain ⟨A,ha,hh,ha'⟩ := restricted_codes F (D := q^256) (by positivity)
    (minimalPart_link hs) (minimalPart_support hs)
  have hd : 0 < 512*lg q*S.card := by unfold lg; positivity
  have he : 8*(arcs F).card ≤ 16*M*q*G.edgeSet.ncard := by rw [arcs_card]; linarith only [hm]
  have hl := code_slack hq hc (ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h₀)))
  have h₁ : 8*A.card ≤ 2^(512*lg q*S.card)*G.edgeSet.ncard :=
    (Nat.mul_le_mul_right _ (show 8 ≤ 2*q^4 from
      (by have := Nat.le_self_pow (by decide : 4 ≠ 0) q; omega))).trans hl
  have ht (g) (h : g ∈ A) : 16*M*q*(512*lg q*S.card) ≤ (relabel (part G S) g).card := by
    rw [tests_card (hh _ h).1,←mul_assoc]
    exact hs.1.le
  obtain ⟨B,hb,hcost⟩ := packed_mark (by positivity : 0 < 16*M*q) hd A
    (fun g => relabel (part G S) g) (arcs F) he h₁ ht
  apply no_budget h (C := bars F (q^256) ∪ B)
  · intro f
    rcases ha' f with ⟨i,hi,hi'⟩|⟨g,hg,hg'⟩
    · exact ⟨i,hi,mem_union_left _ hi'⟩
    obtain ⟨i,hi,hi'⟩ := hb g hg
    exact ⟨i,tests_sub hg' hi,mem_union_right _ hi'⟩
  intro f
  have h₂ := capacity_add (picture f) (bars F (q^256)) B
  have hm' : (picture f ∩ B).card ≤ (arcs F ∩ B).card :=
    card_le_card (inter_subset_inter_right ((mem_copies.mp (picture_mem f)).1))
  have h₃ := bounded_bars hq hg h₀ f
  have h₄ := Nat.mul_le_mul_right (picture f ∩ bars F (q^256)).card
    (show 4 ≤ q^2 by have := Nat.le_self_pow (by decide : 2 ≠ 0) q; omega)
  have := hg.2.2
  omega

section Tours
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def trip (N : X → Finset X) (x : X) : ℕ → Finset (Finset X)
  | 0 => {{x}}
  | t+1 => (N x).biUnion fun y => (trip N y t).image (insert x)

theorem trip_card {N : X → Finset X} {D : ℕ} (h : ∀ i, (N i).card ≤ D)
    (t : ℕ) (x : X) : (trip N x t).card ≤ D^t := by
  induction t generalizing x with
  | zero => simp [trip]
  | succ t ih =>
    rw [trip,pow_succ']
    refine card_biUnion_le.trans ((sum_le_sum (fun y _ => card_image_le.trans (ih y))).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h x)

theorem trip_start {N : X → Finset X} {t : ℕ} {x : X} {S : Finset X}
    (h : S ∈ trip N x t) : x ∈ S := by
  cases t with
  | zero => rw [trip,mem_singleton] at h; rw [h]; simp
  | succ t =>
    rw [trip] at h
    obtain ⟨_,_,hy⟩ := mem_biUnion.mp h
    obtain ⟨T,_,rfl⟩ := mem_image.mp hy
    exact mem_insert_self _ _

theorem trip_add {N : X → Finset X} {t : ℕ} {x i j : X} {S : Finset X}
    (h : S ∈ trip N x t) (hi : i ∈ S) (hj : j ∈ N i) (hi' : i ∈ N j) :
    insert j S ∈ trip N x (t+2) := by
  induction t generalizing x S with
  | zero =>
    rw [trip,mem_singleton] at h
    rw [h,mem_singleton] at hi
    subst i
    rw [h,trip]
    refine mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨insert j {x},?_,by simp⟩⟩
    rw [trip]
    exact mem_biUnion.mpr ⟨x,hi',mem_image.mpr ⟨{x},by simp [trip],rfl⟩⟩
  | succ t ih =>
    by_cases hx : i = x
    · subst x
      rw [trip]
      refine mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨insert j S,?_,by simp [hi]⟩⟩
      rw [trip]
      exact mem_biUnion.mpr ⟨i,hi',mem_image.mpr ⟨S,h,rfl⟩⟩
    rw [trip] at h
    obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hy'
    rw [trip]
    exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr
      ⟨insert j T,ih ht ((mem_insert.mp hi).resolve_left hx),insert_comm _ _ _⟩⟩

theorem walk_support {E : Finset (X × X)} {S : Finset X} (h : linked E S)
    {N : Y → Finset Y} {f : X → Y}
    (hn : ∀ i ∈ S, ∀ j ∈ S, joinPair E i j → f j ∈ N (f i)) :
    ∃ i ∈ S, S.image f ∈ trip N (f i) (2*(S.card-1)) := by
  revert hn
  refine h (fun T => (∀ i ∈ T, ∀ j ∈ T, joinPair E i j → f j ∈ N (f i)) →
    ∃ i ∈ T, T.image f ∈ trip N (f i) (2*(T.card-1))) ?_ ?_
  · exact fun i _ => ⟨i,mem_singleton_self _,by simp [trip]⟩
  intro T i j hi hj he ih hn
  obtain ⟨a,ha,hw⟩ := ih (fun _ hu _ hv => hn _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv))
  have hp : 0 < T.card := card_pos.mpr ⟨i,hi⟩
  refine ⟨a,mem_insert_of_mem ha,?_⟩
  rw [card_insert_of_notMem hj,show 2*(T.card+1-1) = 2*(T.card-1)+2 by omega,image_insert]
  exact trip_add hw (mem_image_of_mem _ hi)
    (hn i (mem_insert_of_mem hi) j (mem_insert_self _ _) he)
    (hn j (mem_insert_self _ _) i (mem_insert_of_mem hi) (flip_join he))
end Tours

section Shadows
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem inside_ends {E : Finset (X × X)} {S : Finset X} (hs : S ∈ chunks E) :
    ends (insidePairs E S) = S := by
  ext i
  rw [mem_ends]
  constructor
  · rintro ⟨j,h|h⟩
    · exact (mem_product.mp (mem_inter.mp h).2).1
    exact (mem_product.mp (mem_inter.mp h).2).2
  intro hi
  have hh := mem_chunks.mp hs
  obtain ⟨j,hj⟩ := mem_ends.mp (hh.2.1 hi)
  have h := hh.2.2 i hi j hj
  exact ⟨j,hj.imp (fun e => mem_inter.mpr ⟨e,mem_product.mpr ⟨hi,h⟩⟩)
    (fun e => mem_inter.mpr ⟨e,mem_product.mpr ⟨h,hi⟩⟩)⟩

theorem ends_relabel (E : Finset (X × X)) (f : X → Y) :
    ends (relabel E f) = (ends E).image f := by
  unfold ends relabel
  rw [image_union,image_image,image_image,image_image,image_image]
  rfl

theorem relabel_iff {E : Finset (X × X)} {S : Finset X} {f : X → Y}
    (hf : Set.InjOn f ↑S) {i j : X} (hi : i ∈ S) (hj : j ∈ S) :
    (f i,f j) ∈ relabel (insidePairs E S) f ↔ (i,j) ∈ E := by
  refine ⟨?_,fun h => mem_relabel.mpr ⟨_,_,mem_inter.mpr ⟨h,mem_product.mpr ⟨hi,hj⟩⟩,rfl,rfl⟩⟩
  intro h
  obtain ⟨u,v,huv,h₁,h₂⟩ := mem_relabel.mp h
  obtain ⟨he,h'⟩ := mem_inter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp h'
  rwa [show u = i from hf hu hi h₁,show v = j from hf hv hj h₂] at he

theorem shared_image {E : Finset (X × X)} {S T : Finset X}
    (hs : S ∈ chunks E) (ht : T ∈ chunks E) {f g : X → Y}
    (hf : Set.InjOn f ↑S) (hg : Set.InjOn g ↑T)
    (he : relabel (insidePairs E S) f = relabel (insidePairs E T) g) :
    ∃ w, mapsChunk E S T w := by
  have h₀ := congrArg ends he
  rw [ends_relabel,ends_relabel,inside_ends hs,inside_ends ht] at h₀
  let w (i : X) := if h : ∃ j ∈ T, g j = f i then h.choose else i
  have hw (i) (hi : i ∈ S) : w i ∈ T ∧ g (w i) = f i := by
    have ha : ∃ j ∈ T, g j = f i := mem_image.mp (h₀ ▸ mem_image_of_mem f hi)
    unfold w
    rw [dif_pos ha]
    exact ha.choose_spec
  refine ⟨w,?_,?_,?_⟩
  · ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (hw _ hj).1
    intro hi
    have hh : g i ∈ S.image f := by rw [h₀]; exact mem_image_of_mem _ hi
    obtain ⟨j,hj,hij⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨j,hj,hg (hw j hj).1 hi ((hw j hj).2.trans hij)⟩
  · intro i hi j hj h
    exact hf hi hj ((hw i hi).2.symm.trans ((congrArg g h).trans (hw j hj).2))
  intro i hi j hj
  rw [←relabel_iff hf hi hj,←relabel_iff hg (hw i hi).1 (hw j hj).1,he,
    (hw i hi).2,(hw j hj).2]

def shadow (E : Finset (X × X)) (S : Finset X) (U : Finset (Finset (Y × Y))) :=
  sel U (fun B => ∃ f : X → Y, Set.InjOn f ↑S ∧ relabel (insidePairs E S) f = B)

theorem rare_image {E : Finset (X × X)} {A : Finset (Finset X)} (h : distinctChunks E A)
    (hp : 0 < A.card) (U : Finset (Finset (Y × Y))) :
    ∃ S ∈ A, A.card * (shadow E S U).card ≤ U.card := by
  have hd : (A : Set (Finset X)).PairwiseDisjoint (fun S => shadow E S U) := by
    intro S hs T ht hne
    apply Finset.disjoint_left.mpr
    intro x hu hv
    obtain ⟨f,hf,h₁⟩ := (mem_sel.mp hu).2
    obtain ⟨g,hg,h₂⟩ := (mem_sel.mp hv).2
    obtain ⟨w,hw⟩ := shared_image (h.1 hs) (h.1 ht) hf hg (h₁.trans h₂.symm)
    exact hne (h.2 _ hs _ ht w hw)
  have he : A.biUnion (fun S => shadow E S U) ⊆ U := by
    intro x hx
    obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
    exact (mem_sel.mp hx).1
  obtain ⟨S,hs,hmin⟩ := exists_min_image A (fun S => (shadow E S U).card) (card_pos.mp hp)
  refine ⟨S,hs,?_⟩
  have hh := (sum_le_sum hmin).trans ((card_biUnion hd).symm.trans_le (card_le_card he))
  rwa [sum_const,smul_eq_mul] at hh

theorem strike_shadow {E : Finset (X × X)} {S : Finset X} (hs : S ∈ chunks E)
    (U : Finset (Finset (Y × Y))) :
    ∃ B : Finset (Y × Y), B.card ≤ (shadow E S U).card ∧
      ∀ f : X → Y, Set.InjOn f ↑S → relabel (insidePairs E S) f ∈ U →
      ∃ e ∈ relabel (insidePairs E S) f, e ∈ B := by
  have he (T) (ht : T ∈ shadow E S U) : T.Nonempty := by
    obtain ⟨f,hf,rfl⟩ := (mem_sel.mp ht).2
    have h : (insidePairs E S).Nonempty := by
      by_contra! hh
      have he := inside_ends hs
      rw [hh] at he
      have hp := linked_nonempty (mem_chunks.mp hs).1
      simp [←he,ends] at hp
    exact h.image _
  obtain ⟨B,hb,hc⟩ := patch id (shadow E S U) he (fun _ => 1) (fun _ => le_rfl)
  exact ⟨B,by simpa using hc,fun f hf h => hb _ (mem_sel.mpr ⟨h,f,hf,rfl⟩)⟩
end Shadows

section Strike
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem dict_bound (A : Finset X) (C : X → Finset Y) (k : ℕ) (h : ∀ i ∈ A, (C i).card ≤ k) :
    (A.biUnion C).card ≤ A.card*k :=
  card_biUnion_le.trans ((sum_le_sum h).trans_eq (by rw [sum_const,smul_eq_mul]))

def strike (U : Finset X) (s j : ℕ) (B : Finset X → Finset X) :=
  (smalls U (s-j)).biUnion fun S => (smalls (B S) j).image (fun T => S ∪ T)

theorem strike_bound (U : Finset X) {s j P Q : ℕ} {B : Finset X → Finset X}
    (hp : 0 < P) (hq : 0 < Q) (hu : U.card ≤ P*(s-j))
    (hb : ∀ S ∈ smalls U (s-j), (B S).card ≤ Q*j) :
    (strike U s j B).card ≤ (3*P)^(s-j)*(3*Q)^j := by
  refine le_trans (dict_bound _ _ _ ?_) (Nat.mul_le_mul_right ((3*Q)^j) (smalls_bound U hp hu))
  exact fun S hs => card_image_le.trans (smalls_bound _ hq (hb S hs))

theorem strike_mem {U S : Finset X} {s j : ℕ} {B : Finset X → Finset X}
    (hs : S ⊆ U) (he : S.card = s) (h : ∃ T ⊆ S, T.card = j ∧ T ⊆ B (S \ T)) :
    S ∈ strike U s j B := by
  obtain ⟨T,ht,h₁,h₂⟩ := h
  exact mem_biUnion.mpr ⟨S \ T,mem_smalls.mpr ⟨sdiff_subset.trans hs,
    by rw [card_sdiff_of_subset ht,h₁,he]⟩,mem_image.mpr
    ⟨T,mem_smalls.mpr ⟨h₂,h₁.le⟩,sdiff_union_of_subset ht⟩⟩

def bucket (K : Finset (Finset X)) (S : Finset X) := sel K (fun B => ∃ x ∈ S, x ∈ B)
def binEdges (K : Finset (Finset X)) := K.biUnion id
def extras (K : Finset (Finset X)) (S : Finset X) :=
  (S ∩ binEdges K).card - (bucket K S).card

omit [DecidableEq X] in
theorem buckets_le {K : Finset (Finset X)} (hk : (K : Set (Finset X)).PairwiseDisjoint id)
    (S : Finset X) : (bucket K S).card ≤ S.card := hit_blocks
      (fun _ h _ h' hne => hk h h' hne) S |>.trans' (card_le_card (by
        intro B hB
        obtain ⟨h,x,hx,hx'⟩ := mem_sel.mp hB
        exact mem_sel.mpr ⟨h,x,hx',hx⟩))

theorem strike_extras {U S : Finset X} {K : Finset (Finset X)} {j : ℕ}
    (hs : S ⊆ U) (hj : j ≤ extras K S) :
    S ∈ strike U S.card j (fun B => binEdges (bucket K B)) := by
  let T := bucket K S
  have pick (B : T) : ∃ x ∈ S, x ∈ B.val := (mem_sel.mp B.property).2
  choose f hf hg using pick
  let P := univ.image f
  have h₀ : P.card ≤ (bucket K S).card := card_image_le.trans_eq (by rw [card_univ,Fintype.card_coe])
  have h₁ : j ≤ ((S ∩ binEdges K) \ P).card := by
    have ht := card_sdiff_add_card_inter (S ∩ binEdges K) P
    have h₁ : ((S ∩ binEdges K) ∩ P).card ≤ P.card := card_le_card inter_subset_right
    unfold extras at hj
    omega
  obtain ⟨L,hl,hc⟩ := exists_subset_card_eq h₁
  refine strike_mem hs rfl ⟨L,fun _ h => (mem_inter.mp (mem_sdiff.mp (hl h)).1).1,hc,?_⟩
  intro i hi
  obtain ⟨hs,hb⟩ := mem_inter.mp (mem_sdiff.mp (hl hi)).1
  obtain ⟨B,hB,hi'⟩ := mem_biUnion.mp hb
  let b : T := ⟨B,mem_sel.mpr ⟨hB,i,hs,hi'⟩⟩
  have hP : f b ∉ L := fun h => (mem_sdiff.mp (hl h)).2 (mem_image_of_mem f (mem_univ b))
  exact mem_biUnion.mpr ⟨B,mem_sel.mpr ⟨hB,_,mem_sdiff.mpr ⟨hf b,hP⟩,hg b⟩,hi'⟩
end Strike

section Rare
variable [Fintype W]

def sends (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (f : V → W) :=
  Set.InjOn f ↑S ∧ ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → H.Adj (f i) (f j)

def tours (F : SimpleGraph W) (D k : ℕ) :=
  sel ((active F).biUnion (fun i => trip (fun j => (cheap F D).neighborFinset j)
    i (2*(k-1)))) (fun U => U.card = k)

theorem tours_count (F : SimpleGraph W) {D : ℕ} (hd : 0 < D) (k : ℕ) :
    (tours F D k).card ≤ 2*F.edgeSet.ncard * D^(2*k) := by
  have hh (i : W) : ((cheap F D).neighborFinset i).card ≤ D := by
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact cheap_max _ _ _
  have hsub : tours F D k ⊆ (active F).biUnion (fun i => trip (fun j =>
      (cheap F D).neighborFinset j) i (2*(k-1))) := fun _ h => (mem_sel.mp h).1
  refine (card_le_card hsub).trans ?_
  exact (dict_bound _ _ _ (fun i _ => trip_card hh _ i)).trans
    (Nat.mul_le_mul (active_bound _) (Nat.pow_le_pow_right hd (by omega)))

omit [Fintype V] in
theorem chunk_tour {G : SimpleGraph V} {F : SimpleGraph W} {D : ℕ}
    {E : Finset (V × V)} (o : Orient G E) {S : Finset V} (hs : S ∈ chunks E)
    {f : V → W} (hf : sends G (cheap F D) S f) :
    S.image f ∈ tours F D S.card := by
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) (h : joinPair E i j) :
      f j ∈ (cheap F D).neighborFinset (f i) :=
    (mem_neighborFinset _ _ _).mpr (hf.2 i hi j hj (o.1.mp h))
  have hh := mem_chunks.mp hs
  obtain ⟨i,hi,hi'⟩ := walk_support (N := fun j => (cheap F D).neighborFinset j)
    (f := f) hh.1 h
  obtain ⟨j,hj⟩ := mem_ends.mp (hh.2.1 hi)
  have hact : f i ∈ active F :=
    mem_active.mpr ((mem_support F).mpr ⟨_,(hf.2 i hi j (hh.2.2 _ hi _ hj) (o.1.mp hj)).1⟩)
  exact mem_sel.mpr ⟨mem_biUnion.mpr ⟨_,hact,hi'⟩,card_image_of_injOn hf.1⟩

theorem rare_bound {q k a R M N e b : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (hr : 0 < R)
    (hm : M ≤ q^4*e) (hn : R^a < N)
    (hc : q^(1024*k)*(N*b) ≤ (2*M*(q^256)^(2*k))*R^a) :
    q^2*b ≤ e := by
  have hp : 0 < q := by omega
  have hn' : 0 < N := (pow_pos hr a).trans hn
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hp (512*k+5)) hn' : 0 < q^(512*k+5)*N)
  calc
    _ = q^(512*k+7)*(N*b) := by
      rw [show 512*k+7 = 512*k+5+2 by omega,pow_add q (512*k+5) 2]
      ac_rfl
    _ ≤ q^(1024*k)*(N*b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))
    _ ≤ _ := hc
    _ ≤ q*(q^4*e)*(q^256)^(2*k)*N := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq hm)) hn.le
    _ = _ := by
      rw [←pow_mul,show 512*k+5 = 256*(2*k)+(4+1) by omega,pow_add,pow_succ' q 4]
      ac_rfl

omit [Fintype V] in
theorem choose_rare {G : SimpleGraph V} {F : SimpleGraph W}
    {E : Finset (V × V)} {A : Finset (Finset V)} {q R a k : ℕ}
    (hq : 2 ≤ q) (hr : 0 < R) (o : Orient G E)
    (hm : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard)
    (ha : distinctChunks E A)
    (hs : ∀ S ∈ A, S.card = k ∧ (insidePairs E S).card = a) (hn : R^a < A.card)
    (P : Finset W → Finset (Finset (W × W)))
    (hc : ∀ U : Finset W, U.card = k → q^(1024*k)*(P U).card ≤ R^a) :
    ∃ S ∈ A, ∃ B : Finset (W × W), q^2*B.card ≤ G.edgeSet.ncard ∧
      ∀ f, sends G (cheap F (q^256)) S f →
      relabel (insidePairs E S) f ∈ P (S.image f) →
      ∃ i ∈ relabel (insidePairs E S) f, i ∈ B := by
  have hp : 0 < q := by omega
  let T := tours F (q^256) k
  let U := T.biUnion P
  obtain ⟨S,hS,h₁⟩ := rare_image ha ((pow_pos hr a).trans hn) U
  obtain ⟨B,hb,h₂⟩ := strike_shadow (ha.1 hS) U
  refine ⟨S,hS,B,?_,?_⟩
  · refine rare_bound hq ((span_profile (ha.1 hS)).1.trans_eq (hs S hS).1) hr hm hn ?_
    have ht := sum_le_sum (s := T) (fun X h => hc X (mem_sel.mp h).2)
    rw [←mul_sum,sum_const,smul_eq_mul] at ht
    exact (Nat.mul_le_mul_left _ (((Nat.mul_le_mul_left _ hb).trans h₁).trans
      card_biUnion_le)).trans (ht.trans (Nat.mul_le_mul_right _
        (tours_count F (pow_pos hp 256) k)))
  intro f hf hh
  have ht := chunk_tour o (ha.1 hS) hf
  rw [(hs S hS).1] at ht
  exact h₂ f hf.1 (mem_biUnion.mpr ⟨_,ht,hh⟩)
end Rare

/- Separate small dense bins in the host and keep the residual graph sparse. -/
section Bins

structure Bins (J R : SimpleGraph V) (K : Finset (Finset (V × V))) (D H s : ℕ) : Prop where
  sub : R ≤ J
  sparse : ∀ U : Finset V, U.card ≤ s → (part R U).card ≤ D*H*U.card
  bins : ∀ B ∈ K, ∃ U : Finset V, U.card ≤ s ∧ B ⊆ U ×ˢ U ∧ D*H*U.card ≤ B.card ∧ both B = B
  sep : (K : Set (Finset (V × V))).PairwiseDisjoint id
  cover : binEdges K ∪ arcs R = arcs J

theorem decompose (J : SimpleGraph V) (D H s : ℕ) : ∃ R K, Bins J R K D H s := by
  by_cases h : ∀ U : Finset V, U.card ≤ s → (part J U).card ≤ D*H*U.card
  · exact ⟨J,∅,le_rfl,h,by simp,by simp,by simp [binEdges]⟩
  push Not at h
  obtain ⟨U,hu,hd⟩ := h
  let B := part J U
  let T := J \ interior J (· ∈ U)
  have he : arcs T = arcs J \ B := by
    ext ⟨i,j⟩
    unfold T B
    rw [Finset.mem_sdiff,mem_arcs,mem_arcs,mem_part,sdiff_adj]
    rfl
  have hb : B ⊆ arcs J := inter_subset_left
  have hn : (arcs T).card < (arcs J).card := by
    rw [he,card_sdiff_of_subset hb]
    have : 0 < B.card := (Nat.zero_le _).trans_lt hd
    have := card_le_card hb
    omega
  obtain ⟨R,K,r⟩ := decompose T D H s
  have hdis (C) (hc : C ∈ K) : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h₁ : x ∈ binEdges K ∪ arcs R := mem_union_left _ (mem_biUnion.mpr ⟨_,hc,hy⟩)
    rw [r.cover,he] at h₁
    exact (mem_sdiff.mp h₁).2 hx
  refine ⟨R,insert B K,r.sub.trans sdiff_le,r.sparse,?_,?_,?_⟩
  · intro C hc
    rcases mem_insert.mp hc with rfl|hh
    · refine ⟨U,hu,inter_subset_right,hd.le,?_⟩
      ext ⟨i,j⟩
      unfold B
      rw [mem_both,joinPair,mem_part,mem_part]
      simp only [adj_comm (G := J) j i]
      tauto
    exact r.bins _ hh
  · intro C hc C' hc' hne
    rcases mem_insert.mp hc with rfl|h <;> rcases mem_insert.mp hc' with rfl|h'
    · exact (hne rfl).elim
    · exact hdis _ h'
    · exact (hdis _ h).symm
    exact r.sep h h' hne
  · change ((insert B K).biUnion id) ∪ arcs R = _
    rw [biUnion_insert,union_assoc]
    change B ∪ (binEdges K ∪ arcs R) = _
    rw [r.cover,he,union_sdiff_of_subset hb]
termination_by (arcs J).card

variable {J R : SimpleGraph V} {K : Finset (Finset (V × V))} {D H s : ℕ}

theorem Bins.size (r : Bins J R K D H s) : ∀ B ∈ K, B.card ≤ s^2 := by
  intro B hb
  obtain ⟨U,hu,hb',_⟩ := r.bins B hb
  refine (card_le_card hb').trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul hu hu

theorem Bins.cost (r : Bins J R K D H s) : ∑ B ∈ K, B.card ≤ 2*J.edgeSet.ncard := by
  rw [← arcs_card,←r.cover]
  refine (card_biUnion r.sep).symm.trans_le ?_
  exact card_le_card subset_union_left

variable [Fintype W]

omit [Fintype V] in
theorem within (G : SimpleGraph W) (F : SimpleGraph V) (f : G.Copy F) (U : Finset V)
    {B : Finset (V × V)} (hb : B ⊆ U ×ˢ U) :
    ∃ S : Finset W, S.card ≤ U.card ∧ (picture f ∩ B).card ≤ (part G S).card := by
  let S := sel univ (fun i => f i ∈ U)
  have he : S.image f ⊆ U := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (mem_sel.mp ha).2
  refine ⟨S,by rw [←card_image_of_injective S f.injective]; exact card_le_card he,?_⟩
  refine le_trans (card_le_card (t := relabel (part G S) (⇑f)) ?_) card_image_le
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp h₁
  have h := mem_product.mp (hb h₂)
  exact mem_relabel.mpr ⟨a,b,mem_part.mpr ⟨mem_arcs.mp ha,mem_sel.mpr ⟨mem_univ _,h.1⟩,
    mem_sel.mpr ⟨mem_univ _,h.2⟩⟩,rfl,rfl⟩

theorem Bins.capacity {G : SimpleGraph W} {F : SimpleGraph V}
    (r : Bins J R K D H s) (h : ∀ S : Finset W, S.card ≤ s → (part G S).card ≤ D*S.card)
    (f : G.Copy F) {L : Finset (Finset (V × V))} (hl : L ⊆ K) :
    H*(picture f ∩ binEdges L).card ≤ ∑ B ∈ L, B.card := by
  have he : picture f ∩ binEdges L ⊆ L.biUnion (fun B => picture f ∩ B) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp h₂
    exact mem_biUnion.mpr ⟨B,hb,mem_inter.mpr ⟨h₁,hi⟩⟩
  refine (Nat.mul_le_mul_left H ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine sum_le_sum ?_
  intro B hb
  obtain ⟨U,hu,hbu,hd,_⟩ := r.bins _ (hl hb)
  obtain ⟨S,hs,hb⟩ := within G F f U hbu
  rw [mul_comm D H,mul_assoc] at hd
  exact (Nat.mul_le_mul_left H (hb.trans ((h S (hs.trans hu)).trans
    (Nat.mul_le_mul_left D hs)))).trans hd

theorem Bins.block {I : Type} {G : SimpleGraph W} {F : SimpleGraph V}
    (r : Bins J R K D H s) (h : ∀ S : Finset W, S.card ≤ s → (part G S).card ≤ D*S.card)
    {b n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hh : 0 < H) (A : Finset I)
    (T : I → Finset (V × V)) (ht : ∀ i ∈ A, n*d ≤ (bucket K (T i)).card)
    (he : 4*b*J.edgeSet.ncard ≤ n*H*G.edgeSet.ncard)
    (ha : 2*b*A.card*s^2 ≤ 2^d*G.edgeSet.ncard) :
    ∃ B : Finset (V × V), (∀ i ∈ A, ∃ x ∈ T i, x ∈ B) ∧
      ∀ f : G.Copy F, b*(picture f ∩ B).card ≤ G.edgeSet.ncard := by
  let w (x : Finset (V × V)) := if x ∈ K then x.card else 0
  have hw : ∀ x, w x ≤ s^2 := fun x => by unfold w; split; exact r.size _ ‹_›; exact Nat.zero_le _
  obtain ⟨L,hl,hc⟩ := weighted_mark (⟨0,hn⟩ : Fin n) A (fun i => bucket K (T i)) w hw ht hd
  have ws (M : Finset (Finset (V × V))) : ∑ x ∈ M, w x = ∑ x ∈ M ∩ K, x.card := by
    unfold w
    rw [←sum_filter]
    congr 1
  rw [ws,ws,univ_inter] at hc
  refine ⟨binEdges (L ∩ K),?_,?_⟩
  · intro i hi
    obtain ⟨B,hb,hb'⟩ := hl i hi
    obtain ⟨h₁,x,hx,h₂⟩ := mem_sel.mp hb
    exact ⟨x,hx,mem_biUnion.mpr ⟨B,mem_inter.mpr ⟨hb',h₁⟩,h₂⟩⟩
  intro f
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*2^d*H by positivity)
  have ha' := ha.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left G.edgeSet.ncard hh))
  have h₀ := (Nat.mul_le_mul_left (n*2^d) (r.capacity (F := F) h f
    (show L ∩ K ⊆ K from inter_subset_right))).trans (hc.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ r.cost) _))
  linarith only [Nat.mul_le_mul_left b h₀,Nat.mul_le_mul_left n ha',Nat.mul_le_mul_left (2^d) he]
end Bins

theorem concentrate {X : Type} (Y : Finset X) {n : ℕ} (hn : n ≤ Y.card) (w : X → ℕ) :
    ∃ S ⊆ Y, S.card = n ∧ n * (∑ x ∈ Y, w x) ≤ Y.card * ∑ x ∈ S, w x := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hn
  obtain ⟨S,hs,hmax⟩ := exists_max_image (Y.powersetCard n) (fun S => ∑ x ∈ S, w x)
    ⟨U,mem_powersetCard.mpr ⟨hu,hc⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hs
  have ht (i) (hi : i ∈ Y \ S) : n * w i ≤ ∑ x ∈ S, w x := by
    rw [←h₂,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨hiy,his⟩ := mem_sdiff.mp hi
    have hni : i ∉ S.erase j := fun h => his (mem_of_mem_erase h)
    have hmem : insert i (S.erase j) ∈ Y.powersetCard n := mem_powersetCard.mpr
      ⟨insert_subset hiy ((erase_subset _ _).trans h₁), by
        rw [card_insert_of_notMem hni,card_erase_add_one hj,h₂]⟩
    have h₃ := hmax _ hmem
    rw [sum_insert hni] at h₃
    have := add_sum_erase S w hj
    omega
  refine ⟨S,h₁,h₂,?_⟩
  have hh := sum_le_sum ht
  rw [←mul_sum,sum_const,smul_eq_mul] at hh
  rw [←sum_sdiff h₁,←card_sdiff_add_card_eq_card h₁,mul_add,add_mul,h₂]
  exact Nat.add_le_add_right hh _

def near (J : SimpleGraph V) (U : Finset V) (i : V) := sel U (J.Adj i)

omit [Fintype V] in
theorem near_sum (J : SimpleGraph V) (X Y : Finset V) :
    ∑ i ∈ X, (near J Y i).card = ∑ i ∈ Y, (near J X i).card := by
  unfold near sel
  simp only [Finset.card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ =>
    if_congr (adj_comm (G := J) j i) rfl rfl))

theorem near_bound (J : SimpleGraph V) (X Y : Finset V) :
    ∑ i ∈ X, (near J Y i).card ≤ (part J (X ∪ Y)).card := by
  let T (i : V) := (near J Y i).image (fun j => (i,j))
  have hd : (X : Set V).PairwiseDisjoint T := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr ?_
    intro e hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,h⟩ := mem_image.mp hj
    exact hne (congrArg Prod.fst h.symm)
  refine le_trans (b := (X.biUnion T).card) ?_ ?_
  · rw [card_biUnion hd]
    exact le_of_eq (sum_congr rfl (fun i _ => (card_image_of_injective (near J Y i)
      (show Function.Injective (fun j => (i,j)) from fun _ _ h => congrArg Prod.snd h)).symm))
  apply card_le_card
  intro e he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  obtain ⟨hy,h⟩ := mem_sel.mp hj
  exact mem_part.mpr ⟨h,mem_union_left _ hi,mem_union_right _ hy⟩

theorem sparse_near {J : SimpleGraph V} {X Y : Finset V} {r d s D : ℕ}
    (h : ∀ S : Finset V, S.card ≤ s → (part J S).card ≤ D*S.card)
    (hs : 2*r ≤ s) (hy : r ≤ Y.card) (hd : 2*D*Y.card < d*r)
    (hx : ∀ i ∈ X, d ≤ (near J Y i).card) : X.card < r := by
  by_contra! hh
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hh
  obtain ⟨S,_,hc,havg⟩ := concentrate Y hy (fun i => (near J T i).card)
  rw [near_sum J Y T] at havg
  have h₀ := sum_le_sum (fun i hi => hx i (ht hi))
  rw [sum_const,smul_eq_mul,he] at h₀
  have hu : (S ∪ T).card ≤ 2*r := (card_union_le _ _).trans (by rw [hc,he,two_mul])
  have hu' := ((near_bound J S T).trans (h _ (hu.trans hs))).trans (Nat.mul_le_mul_left D hu)
  have hc := ((Nat.mul_le_mul_left _ h₀).trans havg).trans (Nat.mul_le_mul_left _ hu')
  have hp : 0 < r := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hd)
  linarith only [Nat.mul_lt_mul_of_pos_left hd hp,hc]

theorem Bins.strike {J R : SimpleGraph V} {K : Finset (Finset (V × V))} {D H s : ℕ}
    (r : Bins J R K D H s) {U : Finset (V × V)} {P Q a j : ℕ}
    (hp : 0 < P) (hq : 0 < Q) (hu : U.card ≤ P*(a-j)) (hv : a*s^2 ≤ Q*j) :
    (D911.strike U a j (fun B => binEdges (bucket K B))).card ≤ (3*P)^(a-j)*(3*Q)^j := by
  apply strike_bound U hp hq hu
  intro S hs
  have hb := (buckets_le r.sep S).trans ((mem_smalls.mp hs).2.trans (Nat.sub_le _ _))
  exact (dict_bound (bucket K S) id _ (fun i hi => r.size _ (mem_sel.mp hi).1)).trans
    ((Nat.mul_le_mul_right _ hb).trans hv)

/- Encode copies on a small dominating seed. A corrected sample gives
checks for all relevant near-neighbour tests and bounds the missed degrees. -/
section Seeds
variable {X I : Type} [Fintype X] [DecidableEq X]

theorem tail_lower {n d : ℕ} (i : Fin n) (S : Finset X) (hs : 4*n*d ≤ S.card) :
    2^d * count (fun f : X → Fin n => (sel S (fun x => f x = i)).card ≤ d) ≤
    Fintype.card (X → Fin n) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hs
  let w (x : X) (c : Fin n) : ℕ := if x ∈ T ∧ c ≠ i then 2 else 1
  have h₁ (x : X) : ∑ c, w x c = if x ∈ T then 2*n-1 else n := by
    by_cases hx : x ∈ T
    · rw [if_pos hx,←add_sum_erase _ _ (mem_univ i)]
      have hh (c) (hc : c ∈ univ.erase i) : w x c = 2 := if_pos ⟨hx,(mem_erase.mp hc).1⟩
      rw [sum_congr rfl hh,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]
      have : w x i = 1 := if_neg (fun h => h.2 rfl)
      omega
    simp [w,hx]
  have hw : ∑ f : X → Fin n, ∏ x, w x (f x) = (2*n-1)^T.card * n^(Fintype.card X-T.card) := by
    rw [←Fintype.prod_sum w,prod_congr rfl (fun x _ => h₁ x),←prod_mul_prod_compl T]
    congr 1
    · exact (prod_congr rfl fun x hx => if_pos hx).trans (prod_const _)
    · rw [←card_compl]
      exact (prod_congr rfl fun x hx => if_neg (mem_compl.mp hx)).trans (prod_const _)
  let B := hits (fun f : X → Fin n => (sel S (fun x => f x = i)).card ≤ d)
  have h₂ (f) (hf : f ∈ B) : 2^T.card ≤ 2^d * ∏ x, w x (f x) := by
    let Z := sel S (fun x => f x = i)
    have hh : (univ.filter (fun x => x ∈ T ∧ f x ≠ i)) = T \ Z := by
      ext x; simp only [mem_filter,mem_univ,true_and,Finset.mem_sdiff,Z,mem_sel]
      exact and_congr_right fun hx => by simp [ht hx]
    unfold w
    rw [←prod_filter,hh,prod_const,←pow_add]
    have h₀ := hit_mem.mp hf
    have h₃ : (T ∩ Z).card ≤ d := (card_le_card inter_subset_right).trans h₀
    exact Nat.pow_le_pow_right (by decide) (by have := card_sdiff_add_card_inter T Z; omega)
  have ha := (sum_le_sum h₂).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const,smul_eq_mul,←mul_sum,hw] at ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^T.card by positivity)
  change 2^d * B.card * _ ≤ _
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ ha).trans ?_
  rw [←mul_assoc,←mul_assoc,←pow_add,show T.card = 2*n*(d+d) by rw [he]; ring,pow_mul,←mul_pow]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bin_half (by positivity : 0 < 2*n)) _)).trans ?_
  rw [←pow_mul,←show T.card = 2*n*(d+d) by rw [he]; ring,mul_pow,mul_assoc,←pow_add,
    Nat.add_sub_of_le (card_le_univ T),Fintype.card_fun,Fintype.card_fin,mul_comm]

omit [Fintype X] in
theorem union_cost (A : Finset I) (T : I → Finset X) (w : X → ℕ) :
    (∑ x ∈ A.biUnion T, w x) ≤ ∑ i ∈ A, ∑ x ∈ T i, w x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (show (∑ x ∈ T a ∪ A.biUnion T, w x) ≤ (∑ x ∈ T a, w x) +
      ∑ x ∈ A.biUnion T, w x from Nat.le.intro sum_union_inter).trans (Nat.add_le_add_left ih _)

theorem net_mark {n d H : ℕ} (i : Fin n) (S : Finset X) (A : Finset (Finset X))
    (w : X → ℕ) (ht : ∀ T ∈ A, T ⊆ S ∧ 4*n*d ≤ T.card ∧ (∑ x ∈ T, w x) ≤ H)
    (hc : n*(A.card*H) ≤ 2^d * ∑ x ∈ S, w x) :
    ∃ U ⊆ S, (∀ T ∈ A, T.card ≤ 4*n*(T ∩ U).card) ∧
      n * (∑ x ∈ U, w x) ≤ 2 * ∑ x ∈ S, w x := by
  let M (f : X → Fin n) := sel S (fun x => f x = i)
  let P (f : X → Fin n) (T : Finset X) := (sel T (fun x => f x = i)).card ≤ T.card/(4*n)
  let B (f : X → Fin n) := sel A (P f)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h₀ : 0 < 4*n := by positivity
  have : Nonempty (Fin n) := ⟨i⟩
  have hm := test_cost (Ω := X → Fin n) S w (fun f x => f x = i) n (fun x _ => count_one i x)
  have ha := test_cost A (fun _ => H) P (2^d) (fun T ht' => by
    have hd : d ≤ T.card/(4*n) := (Nat.le_div_iff_mul_le h₀).mpr (by rw [mul_comm]; exact (ht T ht').2.1)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)).trans
      (tail_lower i T (Nat.mul_div_le _ _)))
  rw [sum_const,smul_eq_mul] at ha
  obtain ⟨f,hf⟩ := draw_two (fun f => ∑ x ∈ M f, w x) (fun f => ∑ _T ∈ B f, H) n
    (2^d) (∑ x ∈ S, w x) (A.card * H) hm ha
  let U := M f ∪ (B f).biUnion id
  refine ⟨U,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_sel.mp h).1
    obtain ⟨T,hT,ht'⟩ := mem_biUnion.mp h
    exact (ht _ (mem_sel.mp hT).1).1 ht'
  · intro T hT
    by_cases hp : P f T
    · have hh : T ⊆ U := fun _ h => mem_union_right _ (mem_biUnion.mpr
        ⟨T,mem_sel.mpr ⟨hT,hp⟩,h⟩)
      rw [inter_eq_left.mpr hh]
      exact Nat.le_mul_of_pos_left _ h₀
    have he : sel T (fun x => f x = i) ⊆ T ∩ U := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sel.mp hx
      exact mem_inter.mpr ⟨h₁,mem_union_left _ (mem_sel.mpr ⟨(ht _ hT).1 h₁,h₂⟩)⟩
    exact ((Nat.div_lt_iff_lt_mul h₀).mp (lt_of_not_ge hp)).le.trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_le_card he))
  have hs : (∑ x ∈ U, w x) ≤ (∑ x ∈ M f, w x) + ∑ _T ∈ B f, H := by
    refine (show (∑ x ∈ U, w x) ≤ (∑ x ∈ M f, w x) +
        ∑ x ∈ (B f).biUnion id, w x from Nat.le.intro sum_union_inter).trans ?_
    exact Nat.add_le_add_left ((union_cost (B f) id w).trans
      (sum_le_sum (fun T hT => (ht _ (mem_sel.mp hT).1).2.2))) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  linarith only [Nat.mul_le_mul_left (n*2^d) hs,hf,hc]

def trials (q : ℕ) := 1536*lg q

theorem sample_seed {q n J : ℕ} {S : Finset X} {A : Finset (Finset X)}
    (hq : 2 ≤ q) (hn : 0 < n) (hn' : n ≤ q) (hp : 0 < S.card) (hj : S.card ≤ J)
    (ha : A.card ≤ q^768*S.card) (ht : ∀ T ∈ A,
      T ⊆ S ∧ 4*n*trials q ≤ T.card ∧ T.card ≤ q^256)
    (c : X → ℕ) (hc : ∀ i ∈ S, c i ≤ q^256) (hs : (∑ i ∈ S, c i) ≤ J) :
    ∃ U ⊆ S, (∀ T ∈ A, T.card ≤ 4*n*(T ∩ U).card) ∧ n * U.card ≤ 4 * S.card ∧
      n * (∑ i ∈ U, c i) ≤ 4*J := by
  let w (i : X) := J + S.card*c i
  have hpos : 0 < q := by omega
  have h₀ (Z : Finset X) : ∑ i ∈ Z, w i = Z.card*J + S.card*(∑ i ∈ Z, c i) := by
    unfold w; rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum]
  have h₁ (T) (hT : T ∈ A) : ∑ i ∈ T, w i ≤ q^256*(q*q^256*J) := by
    have hh := ht _ hT
    refine (sum_le_sum (fun i hi => (show w i ≤ q*q^256*J from ?_))).trans ?_
    · unfold w
      have hm := Nat.mul_le_mul hj (hc i (hh.1 hi))
      have he : J ≤ q^256*J := Nat.le_mul_of_pos_left _ (by positivity)
      refine le_trans ?_ (Nat.mul_le_mul_right J (Nat.mul_le_mul_right (q^256) hq))
      linarith only [hm,he]
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hh.2.2
  have h₂ : n*(A.card*(q^256*(q*q^256*J))) ≤ 2^trials q * ∑ i ∈ S, w i := by
    rw [h₀]
    refine le_trans (Nat.mul_le_mul hn' (Nat.mul_le_mul_right _ ha)) ?_
    have hq' : q*(q^768)*(q^256*(q*q^256)) ≤ 2^trials q := by
      rw [←pow_succ',←pow_succ',←pow_add,←pow_add,trials,mul_comm 1536,pow_mul]
      exact (Nat.pow_le_pow_right hpos (by decide : 768+1+(256+(256+1)) ≤ 1536)).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le _)
    refine le_trans ?_ (Nat.mul_le_mul hq' (Nat.le_add_right _ _))
    exact le_of_eq (by ac_rfl)
  obtain ⟨U,hu,h₃,h₄⟩ := net_mark (⟨0,hn⟩ : Fin n) S A w
    (fun T hT => ⟨(ht _ hT).1,(ht _ hT).2.1,h₁ T hT⟩) h₂
  rw [h₀,h₀] at h₄
  have h₅ := Nat.mul_le_mul_left S.card hs
  refine ⟨U,hu,h₃,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (hp.trans_le hj)
    linarith only [h₄,h₅,Nat.zero_le (n*S.card*∑ i ∈ U, c i)]
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [h₄,h₅,Nat.zero_le (n*U.card*J)]
end Seeds

theorem linked_projection {X : Type} [DecidableEq X] {E : Finset (X × X)} {S : Finset X}
    (h : linked E S) (f : X → X) : linked (relabel (insidePairs E S) f) (S.image f) := by
  intro P hp ha
  refine h (fun T => T ⊆ S → P (T.image f)) ?_ ?_ Subset.rfl
  · intro i _
    rw [image_singleton]
    exact hp _
  intro T i j hi _ he ih ht
  have hT := (insert_subset_iff.mp ht).2
  rw [image_insert]
  by_cases hj : f j ∈ T.image f
  · rw [insert_eq_of_mem hj]
    exact ih hT
  apply ha _ _ _ (mem_image_of_mem f hi) hj _ (ih hT)
  have hj' := (insert_subset_iff.mp ht).1
  exact he.imp (fun e => mem_relabel.mpr ⟨_,_,mem_inter.mpr ⟨e,mem_product.mpr
    ⟨hT hi,hj'⟩⟩,rfl,rfl⟩) (fun e => mem_relabel.mpr ⟨_,_,mem_inter.mpr
      ⟨e,mem_product.mpr ⟨hj',hT hi⟩⟩,rfl,rfl⟩)

def dominates (G : SimpleGraph V) (S U : Finset V) :=
  U ⊆ S ∧ ∀ i ∈ S, ∃ j ∈ U, G.Adj i j

omit [Fintype V] in
theorem dominators {G : SimpleGraph V} {S U : Finset V} (h : dominates G S U) :
    ∃ p : V → V, S.image p = U ∧ ∀ i ∈ S, p i = i ∨ G.Adj i (p i) := by
  have h₁ (i : V) : ∃ j, (i ∈ S → j ∈ U) ∧ (i ∈ U → j = i) ∧ (j = i ∨ G.Adj i j) := by
    by_cases hu : i ∈ U
    · exact ⟨i,fun _ => hu,fun _ => rfl,Or.inl rfl⟩
    by_cases hs : i ∈ S
    · obtain ⟨j,hj,ha⟩ := h.2 _ hs
      exact ⟨j,fun _ => hj,fun hh => (hu hh).elim,Or.inr ha⟩
    exact ⟨i,fun hh => (hs hh).elim,fun _ => rfl,Or.inl rfl⟩
  choose p hp using h₁
  refine ⟨p,?_,fun i _ => (hp i).2.2⟩
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hp i).1 hi
  exact fun hj => mem_image.mpr ⟨j,h.1 hj,(hp j).2.1 hj⟩

def closeNbr (G : SimpleGraph V) (i : V) := insert i (G.neighborFinset i)
def hops (G : SimpleGraph V) (i : V) :=
  (closeNbr G i).biUnion (fun j => (closeNbr G j).biUnion (closeNbr G))

theorem hops_card {G : SimpleGraph V} {D : ℕ} (h : ∀ i, val G i ≤ D) (i : V) :
    (hops G i).card ≤ (D+1)^3 := by
  have h₁ (i) : (closeNbr G i).card ≤ D+1 := by
    refine (card_insert_le _ _).trans ?_
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact Nat.succ_le_succ (h i)
  refine (dict_bound _ _ ((D+1)*(D+1)) (fun j _ =>
    (dict_bound _ _ _ (fun k _ => h₁ k)).trans (Nat.mul_le_mul_right _ (h₁ j)))).trans ?_
  rw [pow_succ',sq]
  exact Nat.mul_le_mul_right _ (h₁ _)

section Coding
variable [Fintype W]

omit [Fintype V] in
theorem hops_send {G : SimpleGraph V} {J : SimpleGraph W} {S U : Finset V}
    {E : Finset (V × V)} (o : Orient G E) {p : V → V}
    (hu : U ⊆ S) (he : S.image p = U) (hp : ∀ i ∈ S, p i = i ∨ G.Adj i (p i))
    {f : V → W} (hf : sends G J S f) {x y : V}
    (h : joinPair (relabel (insidePairs E S) p) x y) : f y ∈ hops J (f x) := by
  have h₀ : ∃ i ∈ S, ∃ j ∈ S, G.Adj i j ∧ p i = x ∧ p j = y := by
    rcases h with h|h
    · obtain ⟨i,j,h,e₁,e₂⟩ := mem_relabel.mp h
      obtain ⟨h,h'⟩ := mem_inter.mp h
      obtain ⟨a,b⟩ := mem_product.mp h'
      exact ⟨i,a,j,b,o.1.mp (Or.inl h),e₁,e₂⟩
    obtain ⟨i,j,h,e₁,e₂⟩ := mem_relabel.mp h
    obtain ⟨h,h'⟩ := mem_inter.mp h
    obtain ⟨a,b⟩ := mem_product.mp h'
    exact ⟨j,b,i,a,o.1.mp (Or.inr h),e₂,e₁⟩
  obtain ⟨i,hi,j,hj,ha,rfl,rfl⟩ := h₀
  have hs (i) (hi : i ∈ S) : p i ∈ S := hu (he ▸ mem_image_of_mem p hi)
  refine mem_biUnion.mpr ⟨f i,?_,mem_biUnion.mpr ⟨f j,mem_insert_of_mem
    ((mem_neighborFinset _ _ _).mpr (hf.2 _ hi _ hj ha)),?_⟩⟩
  · exact mem_insert.mpr ((hp i hi).imp (fun e => congrArg f e.symm)
      (fun e => (mem_neighborFinset _ _ _).mpr (hf.2 _ (hs i hi) _ hi e.symm)))
  exact mem_insert.mpr ((hp j hj).imp (fun e => congrArg f e)
    (fun e => (mem_neighborFinset _ _ _).mpr (hf.2 _ hj _ (hs j hj) e)))

theorem seed_codes {G : SimpleGraph V} (F : SimpleGraph W) {E : Finset (V × V)}
    (o : Orient G E) {S : Finset V} (hs : S ∈ chunks E) {D n : ℕ} (hn : 0 < n) :
    ∃ A : Finset (Finset V × (V → W)),
    A.card ≤ 2*F.edgeSet.ncard * (3*n*(D+1)^3)^(4*S.card/n+1) ∧
    ∀ f : G.Copy F, sends G (cheap F D) S f → ∀ U, dominates G S U → n*U.card ≤ 4*S.card →
    ∃ g, (U,g) ∈ A ∧ ∀ i ∈ U, g i = f i := by
  let a := 4*S.card/n+1
  let M := sel (smalls S a) (dominates G S)
  have ha : S.card ≤ n*a := by
    rw [mul_comm]
    exact (show S.card ≤ 4*S.card by omega).trans ((Nat.div_lt_iff_lt_mul hn).mp
      (Nat.lt_succ_self _)).le
  have hm : M.card ≤ (3*n)^a := (card_le_card (show M ⊆ smalls S a from
    fun _ h => (mem_sel.mp h).1)).trans (smalls_bound _ hn ha)
  have pick (U : M) : ∃ A : Finset (V → W), A.card ≤ 2*F.edgeSet.ncard * ((D+1)^3)^a ∧
      ∀ f : G.Copy F, sends G (cheap F D) S f → ∃ g ∈ A, ∀ i ∈ U.val, g i = f i := by
    obtain ⟨h₁,h₂⟩ := mem_sel.mp U.property
    obtain ⟨p,he,hp⟩ := dominators h₂
    have h := linked_projection (mem_chunks.mp hs).1 p
    rw [he] at h
    obtain ⟨A,hA,h₀⟩ := linked_code h (active F) (hops (cheap F D)) ((D+1)^3)
      (by positivity) (hops_card (cheap_max _ _))
    refine ⟨A,hA.trans (Nat.mul_le_mul (active_bound _) (Nat.pow_le_pow_right
      (by positivity) (mem_smalls.mp h₁).2)),?_⟩
    intro f hf
    refine h₀ f ?_ (fun _ _ _ _ h => hops_send o h₂.1 he hp hf h)
    intro i hi
    have h₃ := (mem_chunks.mp hs).2.1 (h₂.1 hi)
    obtain ⟨j,hj⟩ := mem_ends.mp h₃
    exact mem_active.mpr ((mem_support _).mpr ⟨_,f.toHom.map_adj (o.1.mp hj)⟩)
  choose A hA hB using pick
  refine ⟨univ.biUnion (fun U => (A U).image (Prod.mk U.val)),?_,?_⟩
  · have h := dict_bound (univ : Finset M) (fun U => (A U).image (Prod.mk U.val)) _
      (fun U _ => card_image_le.trans (hA U))
    rw [card_univ,Fintype.card_coe] at h
    refine h.trans ((Nat.mul_le_mul_right _ hm).trans_eq ?_)
    rw [mul_pow (3*n) ((D+1)^3)]
    unfold a
    ac_rfl
  intro f hf U hu hc
  have hU : U ∈ M := mem_sel.mpr ⟨mem_smalls.mpr ⟨hu.1,Nat.le_succ_of_le
    ((Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact hc))⟩,hu⟩
  obtain ⟨g,hg,hh⟩ := hB ⟨U,hU⟩ f hf
  exact ⟨g,mem_biUnion.mpr ⟨⟨U,hU⟩,mem_univ _,mem_image.mpr ⟨g,hg,rfl⟩⟩,hh⟩
end Coding

section Lists
variable [Fintype W]

def miss (G : SimpleGraph V) (R : SimpleGraph W) (f : V → W) (i : V) (x : W) :=
  sel (G.neighborFinset i) (fun j => ¬ R.Adj x (f j))

def flag (G : SimpleGraph V) (P : W → Prop) (f : V → W) (i : V) :=
  sel (G.neighborFinset i) (fun j => P (f j))

def pool (G : SimpleGraph V) (R : SimpleGraph W) (f : V → W) (i : V) :=
  (G.neighborFinset i).biUnion (fun j => R.neighborFinset (f j))

def scheme (G : SimpleGraph V) (R : SimpleGraph W) (P : W → Prop) (f : V → W) (i : V) :=
  insert (G.neighborFinset i) (insert (flag G P f i) ((pool G R f i).image (miss G R f i)))

theorem scheme_small {q : ℕ} {G : SimpleGraph V} {R : SimpleGraph W}
    (hq : 2 ≤ q) (hg : ∀ i, val G i ≤ q^256) (hr : ∀ i, val R i ≤ q^256)
    (P : W → Prop) (f : V → W) (i : V) : (scheme G R P f i).card ≤ q^768 := by
  have h₁ : (pool G R f i).card ≤ q^256*q^256 := by
    have hh (j : V) : (R.neighborFinset (f j)).card ≤ q^256 := by
      rw [card_neighborFinset_eq_degree,←val_eq]; exact hr _
    refine (dict_bound _ _ _ (fun j _ => hh j)).trans ?_
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact Nat.mul_le_mul_right _ (hg _)
  have h₂ := card_image_le (s := pool G R f i) (f := miss G R f i)
  have h₃ := card_insert_le (flag G P f i) ((pool G R f i).image (miss G R f i))
  have h₄ := card_insert_le (G.neighborFinset i) (insert (flag G P f i)
    ((pool G R f i).image (miss G R f i)))
  unfold scheme
  rw [show 768 = 256+256+256 by decide,pow_add,pow_add]
  have h₅ : 2 ≤ q^256 := hq.trans (Nat.le_self_pow (by decide) _)
  have h₆ := Nat.mul_le_mul_left (q^256*q^256) h₅
  have h₇ := Nat.mul_le_mul h₅ h₅
  omega

theorem scheme_sub {G : SimpleGraph V} {R : SimpleGraph W} {P : W → Prop} {f : V → W}
    {i : V} {T : Finset V} (h : T ∈ scheme G R P f i) : T ⊆ G.neighborFinset i := by
  rcases mem_insert.mp h with rfl|h
  · exact Subset.rfl
  rcases mem_insert.mp h with rfl|h
  · exact fun _ h => (mem_sel.mp h).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact fun _ h => (mem_sel.mp h).1

omit [Fintype V] [Fintype W] in
theorem project_card {S : Finset V} {f : V → W} (hf : Set.InjOn f ↑S)
    {T : Finset V} (ht : T ⊆ S) {U : Finset (W × W)} (Y : V → Finset V)
    (hy : ∀ i ∈ T, ∀ j ∈ Y i, j ∈ S ∧ (f i,f j) ∈ U) :
    ∑ i ∈ T, (Y i).card ≤ U.card := by
  let B (i : V) := (Y i).image (fun j => (f i,f j))
  have hd : (T : Set V).PairwiseDisjoint B := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨_,_,rfl⟩ := mem_image.mp he
    obtain ⟨_,_,hh⟩ := mem_image.mp he'
    exact hne (hf (ht hi) (ht hj) (congrArg Prod.fst hh.symm))
  have he (i) (hi : i ∈ T) : (B i).card = (Y i).card := by
    exact card_image_of_injOn (fun _ hj _ hj' h => hf (hy i hi _ hj).1 (hy i hi _ hj').1
      (congrArg Prod.snd h))
  rw [←sum_congr rfl he,←card_biUnion hd]
  apply card_le_card
  intro e h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (hy i hi j hj).2

def runoff (G : SimpleGraph V) (R : SimpleGraph W) (f : V → W) (i : V) :=
  miss G R f i (f i)

theorem runoff_guard {G : SimpleGraph V} {R : SimpleGraph W} {S : Finset V} {f : V → W}
    (hf : Set.InjOn f ↑S) (hc : ∀ i ∈ S, ∀ j, G.Adj i j → j ∈ S) :
    ∑ i ∈ S, (runoff G R f i).card ≤ (relabel (part G S) f \ arcs R).card := by
  refine project_card hf Subset.rfl _ ?_
  intro i hi j hj
  obtain ⟨hg,he⟩ := mem_sel.mp hj
  have ha := (mem_neighborFinset _ _ _).mp hg
  have h' := hc _ hi _ ha
  exact ⟨h',mem_sdiff.mpr ⟨mem_relabel.mpr ⟨i,j,mem_part.mpr ⟨ha,hi,h'⟩,rfl,rfl⟩,
    fun h => he (mem_arcs.mp h)⟩⟩

omit [Fintype W] in
theorem runoff_swap {G : SimpleGraph V} {R : SimpleGraph W} {S U : Finset V} {f : V → W}
    (h : U ⊆ S) (hc : ∀ i ∈ S, ∀ j, G.Adj i j → j ∈ S) :
    ∑ i ∈ S, (runoff G R f i ∩ U).card = ∑ j ∈ U, (runoff G R f j).card := by
  let P (i j : V) := G.Adj i j ∧ ¬ R.Adj (f i) (f j)
  have he (i : V) : runoff G R f i ∩ U = sel U (P i) := by
    ext j
    rw [mem_inter,runoff,miss,mem_sel,mem_neighborFinset,mem_sel]
    unfold P; tauto
  have hh (j : V) (hj : j ∈ U) : runoff G R f j = sel S (fun i => P i j) := by
    ext i
    rw [runoff,miss,mem_sel,mem_neighborFinset,mem_sel]
    unfold P
    rw [adj_comm (G := G) j i,adj_comm (G := R) (f j) (f i)]
    exact ⟨fun h' => ⟨hc _ (h hj) _ h'.1.symm,h'⟩,And.right⟩
  rw [sum_congr rfl (fun i _ => congrArg Finset.card (he i)),
    sum_congr (s₁ := U) rfl (fun j hj => congrArg Finset.card (hh j hj))]
  simp only [sel,card_filter]
  rw [sum_comm]

def roster (G : SimpleGraph V) (R : SimpleGraph W) (B : W → Prop) (n t : ℕ)
    (U : Finset V) (g : V → W) (i : V) :=
  sel (hits B) (fun x => 4*n*t*(miss G R g i x ∩ U).card < val G i)

def present (G : SimpleGraph V) (P : W → Prop) (U : Finset V) (g : V → W) (i : V) :=
  (flag G P g i ∩ U).Nonempty

def checks (G : SimpleGraph V) (R : SimpleGraph W) (P : W → Prop)
    (n t : ℕ) (f : V → W) (U : Finset V) (i : V) :=
  ∀ T ∈ scheme G R P f i, val G i ≤ t*T.card → T.card ≤ 4*n*(T ∩ U).card

omit [Fintype W] in
theorem miss_congr (G : SimpleGraph V) (R : SimpleGraph W)
    {U : Finset V} {g f : V → W} (he : ∀ j ∈ U, g j = f j) (i : V) (x : W) :
    miss G R g i x ∩ U = miss G R f i x ∩ U := by
  ext j
  rw [mem_inter,mem_inter]
  exact and_congr_left (fun hj => by rw [miss,miss,mem_sel,mem_sel,he _ hj])

omit [Fintype W] in
theorem present_congr (G : SimpleGraph V) (P : W → Prop)
    {U : Finset V} {g f : V → W} (he : ∀ j ∈ U, g j = f j) (i : V) :
    present G P U g i ↔ present G P U f i := by
  have h : flag G P g i ∩ U = flag G P f i ∩ U := by
    ext j
    rw [mem_inter,mem_inter]
    exact and_congr_left (fun hj => by rw [flag,flag,mem_sel,mem_sel,he _ hj])
  rw [present,present,h]

variable {G : SimpleGraph V} {R : SimpleGraph W} {P B : W → Prop}
  {n t : ℕ} {U S : Finset V} {g f : V → W} {i : V}

theorem checks.roster {x : W} (h : checks G R P n t f U i)
    (he : ∀ j ∈ U, g j = f j) (hx : x ∈ D911.roster G R B n t U g i) :
    t*(miss G R f i x).card < val G i := by
  by_contra! hu
  have ht : miss G R f i x ∈ scheme G R P f i := by
    by_cases hh : x ∈ pool G R f i
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hh))
    have eq : miss G R f i x = G.neighborFinset i := by
      ext j
      rw [miss,mem_sel]
      exact ⟨And.left,fun hj => ⟨hj,fun a => hh (mem_biUnion.mpr
        ⟨j,hj,(mem_neighborFinset _ _ _).mpr a.symm⟩)⟩⟩
    rw [eq]
    exact mem_insert_self _ _
  have hh := (mem_sel.mp hx).2
  rw [miss_congr G R he] at hh
  linarith only [hu,Nat.mul_le_mul_left t (h _ ht hu),hh]

theorem checks.present (h : checks G R P n t f U i) (hp : 0 < val G i)
    (he : ∀ j ∈ U, g j = f j) (hi : ¬ D911.present G P U g i) :
    t*(flag G P f i).card < val G i := by
  by_contra! hu
  have hh := h _ (mem_insert_of_mem (mem_insert_self (flag G P f i) _)) hu
  rw [present_congr G P he,D911.present,←card_pos] at hi
  rw [Nat.eq_zero_of_not_pos hi,mul_zero] at hh
  rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hu
  exact not_lt.mpr hu hp

theorem find_net {q J : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (hn' : n ≤ q) (ht : 1 ≤ t)
    (hp : 0 < S.card) (hj : S.card ≤ J)
    (hg : ∀ i, val G i ≤ q^256) (hr : ∀ i, val R i ≤ q^256)
    (hmin : ∀ i ∈ S, t*(4*n*trials q) ≤ val G i)
    (hc : ∀ i ∈ S, ∀ j, G.Adj i j → j ∈ S) (hf : Set.InjOn f ↑S)
    (hbad : (relabel (part G S) f \ arcs R).card ≤ J) (P : W → Prop) :
    ∃ U, dominates G S U ∧ n*U.card ≤ 4*S.card ∧
      (∀ i ∈ S, checks G R P n t f U i) ∧
      n*(∑ i ∈ S, (runoff G R f i ∩ U).card) ≤ 4*J := by
  let A := sel (S.biUnion (scheme G R P f)) (fun T => 4*n*trials q ≤ T.card)
  have ha : A.card ≤ q^768*S.card := by
    rw [mul_comm]
    exact (card_le_card (show A ⊆ S.biUnion (scheme G R P f) from fun _ h =>
      (mem_sel.mp h).1)).trans (dict_bound _ _ _ (fun i _ => scheme_small hq hg hr P f i))
  have hd (T) (hT : T ∈ A) : T ⊆ S ∧ 4*n*trials q ≤ T.card ∧ T.card ≤ q^256 := by
    obtain ⟨he,h₀⟩ := mem_sel.mp hT
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp he
    have hm := scheme_sub h'
    refine ⟨fun _ h => hc _ hi _ ((mem_neighborFinset _ _ _).mp (hm h)),h₀,
      (card_le_card hm).trans ?_⟩
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact hg _
  have hw (i) (_ : i ∈ S) : (runoff G R f i).card ≤ q^256 := by
    refine (card_le_card (show runoff G R f i ⊆ G.neighborFinset i from
      fun _ h => (mem_sel.mp h).1)).trans ?_
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact hg _
  obtain ⟨U,hu,h₁,h₂,h₃⟩ := sample_seed hq hn hn' hp hj ha hd
    (fun i => (runoff G R f i).card) hw ((runoff_guard hf hc).trans hbad)
  have h₄ (i) (hi : i ∈ S) : checks G R P n t f U i := by
    intro T hT hm
    exact h₁ T (mem_sel.mpr ⟨mem_biUnion.mpr ⟨i,hi,hT⟩,
      Nat.le_of_mul_le_mul_left ((hmin _ hi).trans hm) ht⟩)
  refine ⟨U,⟨hu,?_⟩,h₂,h₄,by rw [runoff_swap hu hc]; exact h₃⟩
  intro i hi
  have h := h₄ _ hi (G.neighborFinset i) (mem_insert_self _ _)
    (by rw [card_neighborFinset_eq_degree,←val_eq]; exact Nat.le_mul_of_pos_left _ ht)
  have hh : 0 < trials q := by unfold trials lg; positivity
  have h₀ : 0 < (G.neighborFinset i).card := by
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact lt_of_lt_of_le (by positivity) (hmin _ hi)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (h₀.trans_le h))
  exact ⟨_,(mem_inter.mp hj).2,(mem_neighborFinset _ _ _).mp (mem_inter.mp hj).1⟩

def witnesses (G : SimpleGraph V) (R : SimpleGraph W) (f : V → W) (i : V) (L : Finset W) :=
  G.neighborFinset i \ L.biUnion (miss G R f i)

omit [Fintype W] in
theorem witness_mem {L : Finset W} {j : V} :
    j ∈ witnesses G R f i L ↔ G.Adj i j ∧ ∀ x ∈ L, R.Adj x (f j) := by
  rw [witnesses,Finset.mem_sdiff,mem_neighborFinset]
  refine and_congr_right (fun ha => ?_)
  simp [mem_biUnion,miss,mem_sel,mem_neighborFinset,ha]

theorem checks.common {L : Finset W} (h : checks G R P n t f U i)
    (he : ∀ j ∈ U, g j = f j) (hl : L ⊆ D911.roster G R B n t U g i)
    (ht : 2 ≤ t) (hc : 2*L.card ≤ t) :
    val G i ≤ 2*(witnesses G R f i L).card := by
  have hh := (Nat.mul_le_mul_left t (card_biUnion_le (s := L) (t := miss G R f i)))
  rw [mul_sum] at hh
  have hb := hh.trans (sum_le_sum (fun x hx => (h.roster he (hl hx)).le))
  rw [sum_const,smul_eq_mul] at hb
  have h₁ := le_card_sdiff (L.biUnion (miss G R f i)) (G.neighborFinset i)
  rw [card_neighborFinset_eq_degree,←val_eq] at h₁
  unfold witnesses
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
  have h₂ := Nat.mul_le_mul_right (val G i) hc
  have h₃ : val G i ≤ (G.neighborFinset i \ L.biUnion (miss G R f i)).card +
      (L.biUnion (miss G R f i)).card := by omega
  linarith only [hb,h₂,Nat.mul_le_mul_left t h₃]

theorem checks.short {D s : ℕ} (h : checks G R P n t f U i)
    (he : ∀ j ∈ U, g j = f j) (ht : 2 ≤ t)
    (hs : 16*D ≤ s) (hd : 0 < D) (hv : 8*D ≤ val G i)
    (hf : Function.Injective f)
    (hr : ∀ T : Finset W, T.card ≤ s → (part R T).card ≤ D*T.card) :
    (D911.roster G R B n t U g i).card < 8*D := by
  let Y := (G.neighborFinset i).image f
  have hy : Y.card = val G i := by
    unfold Y; rw [card_image_of_injective _ hf,card_neighborFinset_eq_degree,←val_eq]
  refine sparse_near (d := (val G i+1)/2) (Y := Y) hr (by omega) (by omega) ?_ ?_
  · rw [hy]
    have hh : val G i < 4*((val G i+1)/2) := by omega
    linarith only [Nat.mul_lt_mul_of_pos_left hh hd]
  intro x hx
  have hn := h.common he (singleton_subset_iff.mpr hx) ht (by rw [card_singleton]; omega)
  have h₁ : (witnesses G R f i {x}).image f ⊆ near R Y x := by
    intro y h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := witness_mem.mp hj
    exact mem_sel.mpr ⟨mem_image_of_mem f ((mem_neighborFinset _ _ _).mpr ha),
      hb x (mem_singleton_self x)⟩
  have := card_le_card h₁
  rw [card_image_of_injective _ hf] at this
  omega

theorem missed_cost {C J : ℕ} (he : ∀ j ∈ U, g j = f j)
    (hc : n*(∑ i ∈ S, (runoff G R f i ∩ U).card) ≤ C*J)
    {A : Finset V} (ha : A ⊆ S) (hB : ∀ i ∈ A, B (f i))
    (hm : ∀ i ∈ A, f i ∉ roster G R B n t U g i) :
    ∑ i ∈ A, val G i ≤ 4*t*C*J := by
  have h (i) (hi : i ∈ A) : val G i ≤ 4*n*t*(runoff G R f i ∩ U).card := by
    apply le_of_not_gt
    intro hh
    exact hm _ hi (mem_sel.mpr ⟨hit_mem.mpr (hB i hi), by rw [miss_congr G R he]; exact hh⟩)
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum]
  have hs := (Nat.mul_le_mul_left n (sum_le_sum_of_subset (f := fun i =>
    (runoff G R f i ∩ U).card) ha)).trans hc
  linarith only [Nat.mul_le_mul_left (4*t) hs]
end Lists

omit [Fintype V] in
theorem arrangements {X : Type} (S : Finset V) (L : V → Finset X) (g : V → X)
    {D : ℕ} (h : ∀ i ∈ S, (L i).card ≤ D) :
    ∃ A : Finset (V → X), A.card ≤ D^S.card ∧
      ∀ f : V → X, (∀ i ∈ S, f i ∈ L i) → ∃ u ∈ A, ∀ i ∈ S, u i = f i := by
  let extend (u : ∀ i : S, ↥(L i.val)) (i : V) := if hi : i ∈ S then (u ⟨i,hi⟩).val else g i
  refine ⟨univ.image extend,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_pi]
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (show Fintype.card ↥(L i.val) ≤ D by
      rw [Fintype.card_coe]; exact h _ i.property))).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_coe]
  intro f hf
  let u (i : S) : L i.val := ⟨_,hf _ i.property⟩
  exact ⟨_,mem_image_of_mem extend (mem_univ u),fun i hi => by simp [extend,hi,u]⟩

theorem remove_cost (G : SimpleGraph V) (S T : Finset V) :
    (part G S).card ≤ (part G (S \ T)).card + 2*∑ i ∈ T, val G i := by
  let K := T.biUnion fun i => (G.neighborFinset i).image (fun j => (i,j))
  have hk : K.card ≤ ∑ i ∈ T, val G i := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro i _
    rw [val_eq,←card_neighborFinset_eq_degree]
    exact card_image_le
  have hs : part G S ⊆ part G (S \ T) ∪ both K := by
    rintro ⟨i,j⟩ he
    obtain ⟨h,h₁,h₂⟩ := mem_part.mp he
    by_cases hi : i ∈ T
    · exact mem_union_right _ (mem_both.mpr (Or.inl (mem_biUnion.mpr ⟨i,hi,
        mem_image_of_mem _ ((mem_neighborFinset _ _ _).mpr h)⟩)))
    by_cases hj : j ∈ T
    · exact mem_union_right _ (mem_both.mpr (Or.inr (mem_biUnion.mpr ⟨j,hj,
        mem_image_of_mem _ ((mem_neighborFinset _ _ _).mpr h.symm)⟩)))
    exact mem_union_left _ (mem_part.mpr ⟨h,mem_sdiff.mpr ⟨h₁,hi⟩,mem_sdiff.mpr ⟨h₂,hj⟩⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add hk (card_image_le.trans hk))) _))

section Scan
variable [Fintype W]

theorem scan_one {G : SimpleGraph V} (R : SimpleGraph W)
    {n t D b : ℕ} {S : Finset V} (U : Finset V) (g : V → W) :
    ∃ A : Finset (Finset (W × W)), A.card ≤ (2*D)^S.card ∧ (∀ T ∈ A, b ≤ T.card) ∧
      ∀ (F : SimpleGraph W) (f : G.Copy F),
      (∀ i ∈ S, (roster G R (fun _ => True) n t U g i).card < D) →
      (∀ i ∈ U, g i = f i) →
      (∀ T ⊆ S, (∀ i ∈ T, f i ∉ roster G R (fun _ => True) n t U g i) →
        b + 2*∑ i ∈ T, val G i ≤ (part G S).card) → ∃ B ∈ A, B ⊆ picture f := by
  let L := roster G R (fun _ => True) n t U g
  by_cases h : ∀ i ∈ S, (L i).card < D
  swap
  · refine ⟨∅,by simp,by simp,?_⟩
    exact fun _ _ h' => (h h').elim
  obtain ⟨M,hm,ha⟩ := arrangements S (fun i => insert (g i) (L i)) g
    (fun i hi => (card_insert_le _ _).trans (h i hi))
  let P (p : Finset V × (V → W)) := relabel (part G p.1) p.2
  refine ⟨sel ((S.powerset ×ˢ M).image P) (fun T => b ≤ T.card),?_,
    fun _ h => (mem_sel.mp h).2,?_⟩
  · refine (card_le_card (show sel _ _ ⊆ (S.powerset ×ˢ M).image P from
      fun _ h => (mem_sel.mp h).1)).trans (card_image_le.trans ?_)
    rw [card_product,card_powerset,mul_pow]
    exact Nat.mul_le_mul_left _ hm
  intro F f _ _ hc
  let T := sel S (fun i => f i ∉ L i)
  let v (i : V) := if f i ∈ L i then f i else g i
  obtain ⟨u,hu,he⟩ := ha v (fun i _ => by
    unfold v
    split
    · exact mem_insert_of_mem ‹_›
    · exact mem_insert_self _ _)
  have h₀ (i) (hi : i ∈ S \ T) : u i = f i := by
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hi
    exact (he i hs).trans (if_pos (by_contradiction fun h' => ht (mem_sel.mpr ⟨hs,h'⟩)))
  have h₁ : b ≤ (part G (S \ T)).card := by
    have h' := hc T (fun _ hi => (mem_sel.mp hi).1) (fun _ hi => (mem_sel.mp hi).2)
    exact Nat.le_of_add_le_add_right (h'.trans (remove_cost _ _ _))
  refine ⟨_,mem_sel.mpr ⟨mem_image.mpr ⟨(S \ T,u),mem_product.mpr
    ⟨mem_powerset.mpr sdiff_subset,hu⟩,rfl⟩,?_⟩,tests_sub h₀⟩
  apply h₁.trans
  apply ge_of_eq
  apply tests_card
  intro i hi j hj he
  exact f.injective ((h₀ _ hi).symm.trans (he.trans (h₀ _ hj)))

def seed_count (m q n k : ℕ) := 2*m*(3*n*(q^256+1)^3)^(4*k/n+1)

theorem scan_all {G : SimpleGraph V} {F R : SimpleGraph W}
    {q n t D s J b : ℕ} {S : Finset V} {E : Finset (V × V)} (o : Orient G E) (hs : S ∈ chunks E)
    (hq : 2 ≤ q) (hn : 0 < n) (hn' : n ≤ q) (ht : 2 ≤ t)
    (hg : ∀ i, val G i ≤ q^256) (hr : ∀ i, val R i ≤ q^256)
    (hmin : ∀ i ∈ S, t*(4*n*trials q) ≤ val G i)
    (hd : 0 < D) (hd' : 16*D ≤ s) (hval : ∀ i ∈ S, 8*D ≤ val G i)
    (hsp : ∀ T : Finset W, T.card ≤ s → (part R T).card ≤ D*T.card)
    (hj : S.card ≤ J) (hb : b + 32*t*J ≤ (part G S).card) :
    ∃ A : Finset (Finset (W × W)),
      A.card ≤ seed_count F.edgeSet.ncard q n S.card * (2*(8*D))^S.card ∧
      (∀ T ∈ A, b ≤ T.card) ∧ ∀ f : G.Copy F, sends G (cheap F (q^256)) S f →
        (relabel (part G S) (⇑f) \ arcs R).card ≤ J → ∃ B ∈ A, B ⊆ picture f := by
  obtain ⟨M,hm,hm'⟩ := seed_codes F o hs (D := q^256) hn
  choose A ha hc hA using (fun x : Finset V × (V → W) => scan_one (G := G) R
    (S := S) (n := n) (t := t) (D := 8*D) (b := b) x.1 x.2)
  refine ⟨M.biUnion A,(dict_bound _ _ _ (fun i _ => ha i)).trans
    (Nat.mul_le_mul_right _ hm),?_,?_⟩
  · intro T hT
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hT
    exact hc _ _ hi
  intro f hf h
  have h₀ := (mem_chunks.mp hs).2.2
  obtain ⟨U,hu,hc',hcheck,hbad⟩ := find_net hq hn hn' (by omega) (span_profile hs).1 hj
    hg hr hmin (fun _ hi _ h => h₀ _ hi _ (o.1.mpr h)) hf.1 h (fun _ => True)
  obtain ⟨g,hg',he⟩ := hm' f hf U hu hc'
  have hh (T : Finset V) (hT : T ⊆ S)
      (h' : ∀ i ∈ T, f i ∉ roster G R (fun _ => True) n t U g i) :
      b + 2*∑ i ∈ T, val G i ≤ (part G S).card := by
    have hm := missed_cost he hbad hT (fun _ _ => trivial) h'
    linarith only [hm,hb]
  obtain ⟨B,hB,hb'⟩ := hA (U,g) F f
    (fun i hi => (hcheck i hi).short he ht hd' hd (hval i hi) f.injective hsp) he hh
  exact ⟨_,mem_biUnion.mpr ⟨_,hg',hB⟩,hb'⟩
end Scan

theorem part_eq (G : SimpleGraph V) (S : Finset V) :
    part G S = arcs (interior G (· ∈ S)) := by
  ext ⟨x,y⟩
  rw [mem_part,mem_arcs]
  rfl

theorem side_price {G : SimpleGraph V} {P : ℕ} (h : lightSide G P) (S : Finset V) :
    (part G S).card ≤ 2*P*S.card := by
  let Y := sel S (fun i => val G i ≤ P)
  have hc := cover_bound (interior G (· ∈ S)) Y (fun _ _ e =>
    (h e.1).imp (fun hi => mem_sel.mpr ⟨e.2.1,hi⟩) (fun hj => mem_sel.mpr ⟨e.2.2,hj⟩))
  have hh := hc.trans (sum_le_sum (fun i hi =>
    (val_mono (interior_le G (· ∈ S)) i).trans (mem_sel.mp hi).2))
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  rw [part_eq,arcs_card,mul_assoc]
  exact Nat.mul_le_mul_left 2 (hh.trans (Nat.mul_le_mul_left _
    (card_le_card (show Y ⊆ S from fun _ hi => (mem_sel.mp hi).1))))

def trim (F : SimpleGraph V) (D P : ℕ) :=
  cheap F D \ interior F (fun i => P < val F i)

theorem trim_light (F : SimpleGraph V) (D P : ℕ) : lightSide (trim F D P) P := by
  intro i j e
  obtain ⟨ha,hb⟩ := (sdiff_adj _ _ _ _).mp e
  have hs : trim F D P ≤ F := le_trans sdiff_le (interior_le _ _)
  by_cases h : P < val F i
  · exact Or.inr ((val_mono hs j).trans (not_lt.mp fun h' => hb ⟨ha.1,h,h'⟩))
  exact Or.inl ((val_mono hs i).trans (not_lt.mp h))

def hub (F : SimpleGraph V) (P : ℕ) := arcs (interior F (fun i => P < val F i))

section Pruning
variable [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}

theorem hub_cost {P C : ℕ} (h : ∀ S : Finset V, (part G S).card ≤ C*S.card)
    (f : G.Copy F) : P*(picture f ∩ hub F P).card ≤ C*(2*F.edgeSet.ncard) := by
  let U := sel univ (fun i => P < val F i)
  have hu : hub F P ⊆ U ×ˢ U := by
    rintro ⟨i,j⟩ hi
    have hh := mem_arcs.mp hi
    exact mem_product.mpr ⟨mem_sel.mpr ⟨mem_univ _,hh.2.1⟩,mem_sel.mpr ⟨mem_univ _,hh.2.2⟩⟩
  obtain ⟨S,hs,he⟩ := within G F f U hu
  have hc := he.trans ((h S).trans (Nat.mul_le_mul_left _ hs))
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (expensive F (fun i => i) Function.injective_id P)

theorem trimmed {D P : ℕ} (f : G.Copy F) (h : ¬∃ x ∈ picture f, x ∈ bars F D ∪ hub F P)
    (S : Finset V) : sends G (trim F D P) S f := by
  have hh := picture_link (D := D) f (fun ⟨i,hi,hb⟩ => h ⟨i,hi,mem_union_left _ hb⟩)
  refine ⟨f.injective.injOn,fun i _ j _ e => (sdiff_adj _ _ _ _).mpr ⟨hh e,?_⟩⟩
  exact fun he => h ⟨(f i,f j),mem_relabel.mpr ⟨_,_,mem_arcs.mpr e,rfl,rfl⟩,
    mem_union_right _ (mem_arcs.mpr he)⟩

omit [Fintype V] [Fintype W] in
theorem sends.mono {S : Finset V} {g : V → W} {J : SimpleGraph W}
    (h : sends G J S g) (hle : J ≤ F) : sends G F S g :=
  ⟨h.1,fun _ hi _ hj he => hle (h.2 _ hi _ hj he)⟩

theorem sends.sub {S : Finset V} {g : V → W} (h : sends G F S g) :
    relabel (part G S) g ⊆ part F (S.image g) := by
  intro e he
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hi,hj⟩ := mem_part.mp hij
  exact mem_part.mpr ⟨h.2 _ hi _ hj ha,mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩
end Pruning

def frame {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × X)) (S : Finset X) (f : X → Y) := relabel (insidePairs E S) f

section Frames
variable {E : Finset (V × V)} {S : Finset V} {G : SimpleGraph V} {g : V → W}

omit [Fintype V] in
theorem frame_card (h : Set.InjOn g ↑S) :
    (frame E S g).card = (insidePairs E S).card := by
  apply card_image_of_injOn
  intro i hi j hj h'
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_inter.mp hi).2
  obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_inter.mp hj).2
  exact Prod.ext (h h₁ h₃ (congrArg Prod.fst h')) (h h₂ h₄ (congrArg Prod.snd h'))

omit [Fintype V] in
theorem frame_eq {f : V → W} (h : ∀ i ∈ S, g i = f i) :
    frame E S g = frame E S f := by
  refine image_congr (fun i hi => ?_)
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_inter.mp hi).2
  exact Prod.ext (h _ h₁) (h _ h₂)

theorem frame_both (o : Orient G E) (S : Finset V) (g : V → W) :
    both (frame E S g) = relabel (part G S) g := by
  rw [←both_inside o]
  ext ⟨i,j⟩
  simp only [mem_both,joinPair,frame,mem_relabel]
  constructor
  · rintro (⟨a,b,ha,rfl,rfl⟩|⟨a,b,ha,rfl,rfl⟩)
    · exact ⟨_,_,Or.inl ha,rfl,rfl⟩
    exact ⟨_,_,Or.inr ha,rfl,rfl⟩
  rintro ⟨a,b,ha,rfl,rfl⟩
  exact ha.imp (fun h => ⟨a,b,h,rfl,rfl⟩) (fun h => ⟨b,a,h,rfl,rfl⟩)

theorem frame_sub (o : Orient G E) (S : Finset V) (g : V → W) :
    frame E S g ⊆ relabel (part G S) g := by rw [←frame_both o]; exact subset_union_left

variable [Fintype W] {F J R : SimpleGraph W} {K : Finset (Finset (W × W))} {D H s : ℕ}

theorem Bins.leftover {j : ℕ} (o : Orient G E) (r : Bins J R K D H s)
    (hf : sends G J S g) (he : extras K (frame E S g) < j)
    (hb : (bucket K (frame E S g)).card ≤ j) :
    (relabel (part G S) g \ arcs R).card ≤ 4*j := by
  let A := frame E S g
  have h₁ : (A ∩ binEdges K).card ≤ 2*j := by
    change extras K A < j at he
    change (bucket K A).card ≤ j at hb
    unfold extras at he
    omega
  have h₂ : A ⊆ arcs J := (frame_sub o S g).trans (hf.sub.trans inter_subset_left)
  have h₃ {e} (ha : e ∈ A) (h : e ∉ arcs R) : e ∈ A ∩ binEdges K := by
    have h₄ := h₂ ha
    rw [←r.cover] at h₄
    exact mem_inter.mpr ⟨ha,(mem_union.mp h₄).resolve_right h⟩
  rw [←frame_both o]
  have hs : both A \ arcs R ⊆ both (A ∩ binEdges K) := by
    rintro ⟨i,k⟩ h
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    exact mem_both.mpr ((mem_both.mp h).imp (fun he => h₃ he hn)
      (fun he => h₃ he (fun h' => hn (mem_arcs.mpr (mem_arcs.mp h').symm))))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  exact (Nat.add_le_add h₁ (card_image_le.trans h₁)).trans (by omega)

theorem Bins.thin {q b n j : ℕ} (o : Orient G E) (hs : S ∈ chunks E) (r : Bins J R K D H s)
    (hq : 64 ≤ q) (hn : 0 < n) (hh : 0 < H)
    (hm : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard) (hb : b*s^2 ≤ q^4)
    (he : 4*b*J.edgeSet.ncard ≤ n*H*G.edgeSet.ncard)
    (hj : n*(512*lg q*S.card) ≤ j) (h : ∀ T : Finset V, T.card ≤ s → (part G T).card ≤ D*T.card) :
    ∃ C : Finset (W × W), (∀ f : G.Copy F, b*(picture f ∩ C).card ≤ G.edgeSet.ncard) ∧
    ∀ f : G.Copy F, (¬ ∃ i ∈ picture f, i ∈ bars F (q^256) ∪ C) →
      (bucket K (frame E S (⇑f))).card ≤ j := by
  have hs' := mem_chunks.mp hs
  have hl : linked (arcs G) S := by
    intro P h₁ h₂
    exact hs'.1 _ h₁ (fun _ _ _ hi hj he => h₂ _ _ _ hi hj (join_arcs.mpr (o.1.mp he)))
  have hsub := hs'.2.1
  rw [o.ends_eq] at hsub
  have ph : 0 < q := by omega
  obtain ⟨A,ha,_,hA⟩ := restricted_codes F (D := q^256) (by positivity) hl hsub
  let T (g : V → W) := frame E S g
  let L := sel A (fun g => j < (bucket K (T g)).card)
  have hd : 0 < 512*lg q*S.card := by have := (span_profile hs).1; unfold lg; positivity
  have h₀ := (card_le_card (show L ⊆ A from fun _ h => (mem_sel.mp h).1)).trans ha
  have h₁ := code_slack hq (span_profile hs).1 (h₀.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 hm)))
  have h₂ : 2*b*L.card*s^2 ≤ 2^(512*lg q*S.card)*G.edgeSet.ncard := by
    exact (le_of_eq (by ac_rfl : 2*b*L.card*s^2 = 2*(b*s^2)*L.card)).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hb)).trans h₁)
  obtain ⟨C,hc,hc'⟩ := r.block (F := F) h hn hd hh L T
    (fun _ hx => hj.trans (mem_sel.mp hx).2.le) he h₂
  refine ⟨C,hc',?_⟩
  intro f hf
  rcases hA f with ⟨i,hi,hb⟩|⟨g,hg,hg'⟩
  · exact (hf ⟨i,hi,mem_union_left _ hb⟩).elim
  rw [←frame_eq hg']
  by_contra! hbad
  obtain ⟨i,hi,hc⟩ := hc g (mem_sel.mpr ⟨hg,hbad⟩)
  exact hf ⟨i,tests_sub hg' (frame_sub o _ _ hi),mem_union_right _ hc⟩
end Frames

theorem swap_price {P Q R a j m : ℕ} (hp : 0 < P) (hm : a ≤ m*j) (hj : j ≤ a)
    (hr : R ≤ P) (h : P^m * Q ≤ R^m * P) :
    P^(a-j)*Q^j ≤ R^a := by
  have hh := Nat.pow_le_pow_left h j
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at hh
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp (m*j+j-a))
  calc
    _ = P^(m*j)*Q^j := by
      rw [←mul_assoc,←pow_add,show m*j+j-a+(a-j)=m*j by omega]
    _ ≤ _ := hh
    _ ≤ _ := by
      rw [show m*j = m*j-a+a by omega,pow_add]
      refine (Nat.mul_le_mul_right (P^j) (Nat.mul_le_mul_right (R^a)
        (Nat.pow_le_pow_left hr (m*j-a)))).trans_eq ?_
      rw [show m*j-a+a+j-a = m*j-a+j by omega,pow_add]
      exact mul_right_comm _ _ _

theorem leak_price {q C k a : ℕ} (hk : q*k ≤ 2*C*a) (hq : 0 < q)
    (h : q^(2048*C) ≤ 2^q) : q^(1024*k) ≤ 2^a := by
  apply (Nat.pow_le_pow_iff_left hq.ne').mp
  rw [←pow_mul,←pow_mul]
  refine (Nat.pow_le_pow_right hq (show 1024*k*q ≤ 2048*C*a by linarith only [hk])).trans ?_
  rw [pow_mul q,mul_comm a q,pow_mul 2]
  exact Nat.pow_le_pow_left h _

theorem union_price {q k a R m n : ℕ} (h : q^(1024*k) ≤ 2^a) (ha : 0 < a)
    (hm : 4^a*m ≤ R^a) (hn : 4^a*n ≤ R^a) : q^(1024*k)*(m+n) ≤ R^a := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  have h₁ : 2*2^a ≤ 4^a := by
    rw [show 4 = 2*2 from rfl,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  linarith only [Nat.mul_le_mul_right (m+n) h₁,hm,hn]

theorem compress_price {P Q R a j m : ℕ} (hp : 0 < P) (hm : a ≤ m*j) (hj : j ≤ a)
    (hr : R ≤ 12*P) (h : (12*P)^m * (12*Q) ≤ R^m * (12*P)) :
    4^a*((3*P)^(a-j)*(3*Q)^j) ≤ R^a := by
  refine (le_of_eq ?_).trans (swap_price (by positivity : 0 < 12*P) hm hj hr h)
  rw [show 12*P=4*(3*P) by ring,show 12*Q=4*(3*Q) by ring,mul_pow 4,mul_pow 4,
    mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel hj]

structure Prices (q C H s L b n Z R P Q : ℕ) : Prop where
  big : 64 ≤ q
  high : 0 < H
  base : 0 < R
  left : 0 < P
  right : 0 < Q
  freq : 0 < n
  toll : b ≤ q^2
  block : b*s^2 ≤ q^4
  tour : q^(2048*C) ≤ 2^q
  gap : 2 ≤ Z
  times : 2*C*Z*n*(512*lg q) ≤ q
  rate : 8*C*L ≤ q*P
  jump : 2*Z*s^2 ≤ Q
  cheap : R ≤ 12*P
  penalty : (12*P)^(2*Z)*(12*Q) ≤ R^(2*Z)*(12*P)

theorem Prices.key {q C H s L b n Z R P Q k a : ℕ}
    (z : Prices q C H s L b n Z R P Q) (hk : 0 < k) (h : q*k ≤ 2*C*a) :
    n*(512*lg q*k) ≤ a/Z ∧ k ≤ a/Z ∧ a ≤ 2*Z*(a/Z) ∧ 2*L*k ≤ P*(a-a/Z) ∧ a*s^2 ≤ Q*(a/Z) := by
  have hq := z.big
  have hz := z.gap
  have hz' : 0 < Z := by omega
  have hp : 0 < C := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero,zero_mul] at h
    exact not_lt.mpr h (by positivity)
  have hh : n*(512*lg q*k) ≤ a/Z := by
    apply (Nat.le_div_iff_mul_le hz').mpr
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
    exact (le_of_eq (by ac_rfl)).trans ((Nat.mul_le_mul_right k z.times).trans h)
  have hh' : k ≤ a/Z := le_trans (by
    rw [←mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos z.freq (Nat.mul_pos (by decide) (Nat.succ_pos _)))) hh
  have h₁ : 2*(a/Z) ≤ a :=
    (Nat.mul_le_mul_right _ hz).trans (Nat.mul_div_le _ _)
  have h₂ : a ≤ 2*Z*(a/Z) := by
    have h' := (Nat.div_lt_iff_lt_mul hz').mp (Nat.lt_succ_self (a/Z))
    have h₀ : Z ≤ Z*(a/Z) := Nat.le_mul_of_pos_right _ (hk.trans_le hh')
    linarith only [h',h₀]
  refine ⟨hh,hh',h₂,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*C by positivity)
    have h₀ := (Nat.mul_le_mul_right k z.rate).trans (le_trans (le_of_eq
      (by ac_rfl : q*P*k = P*(q*k))) (Nat.mul_le_mul_left P h))
    linarith only [h₀,Nat.mul_le_mul_left (2*C*P) (show a ≤ 2*(a-a/Z) by omega)]
  exact (Nat.mul_le_mul_right _ h₂).trans ((le_of_eq (by ac_rfl)).trans
    (Nat.mul_le_mul_right (a/Z) z.jump))

/- Select one target chunk on which all cheap embeddings avoid a prescribed
small collection of exceptional frames. The first use boosts the diversity bound. -/
section Focus
variable [Fintype W] {G : SimpleGraph V} {F J R : SimpleGraph W}
  {E : Finset (V × V)} {K : Finset (Finset (W × W))} {q C H s L b n Z r P Q D : ℕ}

theorem focus (z : Prices q C H s L b n Z r P Q) (o : Orient G E)
    (hg : ∀ i ∈ G.support, q ≤ C*val G i)
    (hsp : ∀ T : Finset V, T.card ≤ s → (part G T).card ≤ D*T.card)
    (h : varied E r) (hm : F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard)
    (hJ : lightSide J L) (hle : J ≤ cheap F (q^256))
    (he : 4*b*J.edgeSet.ncard ≤ n*H*G.edgeSet.ncard)
    (w : Bins J R K D H s)
    (bad : ℕ → Finset W → Finset (Finset (W × W)))
    (hc : ∀ a (U : Finset W), 0 < U.card → q*U.card ≤ 2*C*a → 4^a*(bad a U).card ≤ r^a) :
    ∃ S ∈ chunks E, ∃ B : Finset (W × W),
      (∀ f : G.Copy F, b*(picture f ∩ B).card ≤ 2*G.edgeSet.ncard) ∧
      ∀ f : G.Copy F, sends G J S f → (¬ ∃ i ∈ picture f, i ∈ bars F (q^256) ∪ B) →
        (relabel (part G S) (⇑f) \ arcs R).card ≤ 4*((insidePairs E S).card/Z) ∧
        frame E S (⇑f) ∉ bad (insidePairs E S).card (S.image (⇑f)) := by
  obtain ⟨A,k,a,hA,hs,hn⟩ := h
  obtain ⟨T,hT⟩ := card_pos.mp ((pow_pos z.base a).trans hn)
  have ht := chunk_volume o hg (hA.1 hT)
  have hk := (span_profile (hA.1 hT)).1
  rw [(hs _ hT).1,(hs _ hT).2] at ht
  rw [(hs _ hT).1] at hk
  have hq := z.big
  have ha : 0 < a := Nat.pos_of_mul_pos_left ((show 0 < q*k by positivity).trans_le ht)
  obtain ⟨hj,_,hm',hp,hq'⟩ := z.key hk ht
  let j := a/Z
  let Y (U : Finset W) := strike (part J U) a j (fun X => binEdges (bucket K X))
  have hy (U : Finset W) (hu : U.card = k) :
      q^(1024*k)*(Y U ∪ bad a U).card ≤ r^a := by
    have h₀ := w.strike z.left z.right ((side_price hJ U).trans (by rw [hu]; exact hp)) hq'
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
      (union_price (leak_price ht (by omega) z.tour) ha ?_
        (hc _ _ (hu.symm ▸ hk) (by rw [hu]; exact ht)))
    exact (Nat.mul_le_mul_left _ h₀).trans
      (compress_price z.left hm' (Nat.div_le_self _ _) z.cheap z.penalty)
  obtain ⟨S,hS,B,hb,hb'⟩ := choose_rare (q := q) (by omega) z.base o hm hA hs hn
    (fun U => Y U ∪ bad a U) hy
  have hh : S ∈ chunks E := hA.1 hS
  obtain ⟨B',hb₁,hb₂⟩ := w.thin (j := a/Z) o hh z.big z.freq z.high hm z.block he
    (by rw [(hs _ hS).1]; exact hj) hsp
  refine ⟨S,hh,B ∪ B',?_,?_⟩
  · intro f
    refine (Nat.mul_le_mul_left b (capacity_add _ _ _)).trans ?_
    rw [mul_add,two_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul z.toll (card_le_card inter_subset_right)).trans hb)
      (hb₁ f)
  intro f hf hf'
  rw [(hs _ hS).2]
  have h₁ : frame E S (⇑f) ∉ Y (S.image (⇑f)) ∪ bad a (S.image (⇑f)) := by
    intro h'
    obtain ⟨x,hx,hx'⟩ := hb' _ (hf.mono hle) h'
    exact hf' ⟨x,tests_sub (f := f) (fun _ _ => rfl) (frame_sub o _ _ hx),
      mem_union_right _ (mem_union_left _ hx')⟩
  refine ⟨w.leftover o hf ?_ (hb₂ f ?_),fun hx => h₁ (mem_union_right _ hx)⟩
  · by_contra! hbad
    apply h₁
    apply mem_union_left
    have h' := strike_extras ((frame_sub o S (⇑f)).trans hf.sub) hbad
    rwa [frame_card hf.1,(hs _ hS).2] at h'
  exact fun ⟨i,hi,hb⟩ => hf' ⟨i,hi,(mem_union.mp hb).elim (mem_union_left _)
    (fun h => mem_union_right _ (mem_union_right _ h))⟩
end Focus

theorem seed_rate {q k u n m e : ℕ} (hq : 64 ≤ q) (hu : 0 < u)
    (hn : 8192*u*lg q ≤ n) (hn' : n ≤ q) (hk : n ≤ k) (hm : m ≤ q^4*e) :
    q^32 * seed_count m q n k ≤ 2^(k/u) * e := by
  have hp : 0 < q := by omega
  have hl : 0 < lg q := Nat.succ_pos _
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h₁ : q^256+1 ≤ q^257 := by
    rw [pow_succ q 256]
    have hh := Nat.mul_le_mul_left (q^256) (show 2 ≤ q by omega)
    have := pow_pos hp 256
    omega
  have h₂ : 3*n*(q^256+1)^3 ≤ q^1024 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3 ≤ q) hn')
      (Nat.pow_le_pow_left h₁ _)).trans ?_
    rw [←sq,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  let a := 4*k/n+1
  have h₃ : n*a ≤ 5*k := by
    unfold a
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (4*k) n
    omega
  have h₄ : lg q * (37+1024*a) ≤ k/u := by
    apply (Nat.le_div_iff_mul_le hu).mpr
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8192 by decide)
    have h₅ := (Nat.mul_le_mul_right _ hn).trans h₃
    have h₆ := hn.trans hk
    linarith only [h₅,h₆,Nat.zero_le k]
  have h₅ := (Nat.mul_le_mul_left (q^32) (Nat.mul_le_mul
    (Nat.mul_le_mul (by omega : 2 ≤ q) hm) (Nat.pow_le_pow_left h₂ a)))
  refine h₅.trans ?_
  rw [←pow_mul,←mul_assoc q,←pow_succ',mul_right_comm _ e,←pow_add,←mul_assoc,←pow_add]
  refine Nat.mul_le_mul_right e ?_
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le _).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (Nat.mul_le_mul_left _ ?_) h₄
  omega

section Quality
variable [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
  {E : Finset (V × V)} {q C M s D : ℕ}

structure Ticket (q C M s D : ℕ) (E : Finset (V × V)) (G : SimpleGraph V)
    (F : SimpleGraph W) : Prop where
  large : 64 ≤ q
  cpos : 1 ≤ C
  mpos : 0 < M
  mcap : M ≤ q
  orient : Orient G E
  low : ∀ i ∈ G.support, q ≤ C*val G i
  fits : Fits q G
  hosts : Hosts F G
  budget : F.edgeSet.ncard ≤ M*q*G.edgeSet.ncard
  sparse : ∀ T : Finset V, T.card ≤ s → (part G T).card ≤ D*T.card

omit [Fintype W] in
theorem Ticket.fees (h : Ticket q C M s D E G F) :
    F.edgeSet.ncard ≤ q^4*G.edgeSet.ncard :=
  h.budget.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ h.mcap).trans
    (by rw [←sq]; have := h.large; exact Nat.pow_le_pow_right (by omega) (by decide))))

theorem Ticket.hered (h : Ticket q C M s D E G F) (S) :
    (part G S).card ≤ 16*M*q*(512*lg q)*S.card :=
  hereditary h.large h.mpos h.mcap h.fits h.hosts h.budget S

omit [Fintype W] in
theorem Ticket.vals (h : Ticket q C M s D E G F) (i) : val G i ≤ q^256 := by
  have hp : 0 < q := lt_of_lt_of_le (by decide) h.large
  by_contra! hh
  have hs := (G.degree_pos_iff_mem_support i).mp (by rw [←val_eq]; exact (Nat.zero_le _).trans_lt hh)
  exact not_lt.mpr ((h.fits.1 i hs).trans (Nat.pow_le_pow_right hp (by decide))) hh

omit [Fintype W] in
theorem Ticket.floor {S : Finset V} (h : Ticket q C M s D E G F) (hs : S ∈ chunks E)
    {n : ℕ} (hn : C*n ≤ q) (i) (hi : i ∈ S) : n ≤ val G i := by
  apply Nat.le_of_mul_le_mul_left _ h.cpos
  exact hn.trans (h.low _ (mem_active.mp (by rw [←h.orient.ends_eq]; exact (mem_chunks.mp hs).2.1 hi)))

omit [Fintype W] in
theorem Ticket.order {S : Finset V} (h : Ticket q C M s D E G F) (hs : S ∈ chunks E)
    {n : ℕ} (hn : C*n ≤ q) : n ≤ S.card := by
  obtain ⟨i,hi⟩ := linked_nonempty (mem_chunks.mp hs).1
  refine (h.floor hs hn i hi).trans ?_
  rw [val_eq,←card_neighborFinset_eq_degree]
  exact card_le_card (fun _ hj => (mem_chunks.mp hs).2.2 _ hi _
    (h.orient.1.mpr ((mem_neighborFinset _ _ _).mp hj)))

theorem Ticket.pruning {b P : ℕ} (h : Ticket q C M s D E G F)
    (hb : b ≤ q^2) (hp : 0 < P) (ht : 2*b*(16*M*q*(512*lg q))*(M*q) ≤ P)
    (f : G.Copy F) :
    b*(picture f ∩ (bars F (q^256) ∪ hub F P)).card ≤ 2*G.edgeSet.ncard := by
  refine (Nat.mul_le_mul_left _ (capacity_add _ _ _)).trans ?_
  rw [mul_add,two_mul]
  refine Nat.add_le_add ((Nat.mul_le_mul_right _ hb).trans
    (bounded_bars h.large h.fits h.fees f)) ?_
  apply Nat.le_of_mul_le_mul_left _ hp
  have h₁ := (hub_cost (P := P) h.hered f).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 2 h.budget))
  linarith only [Nat.mul_le_mul_left b h₁,Nat.mul_le_mul_right G.edgeSet.ncard ht]

theorem Ticket.boost [Nonempty V] (h : Ticket q C M s D E G F)
    {H L b n Z r P Q R v l : ℕ} (z : Prices q C H s L b n Z r P Q)
    (hr : 524288*C*r*lg q ≤ q)
    (hp : 0 < L) (ht : 2*b*(16*M*q*(512*lg q))*(M*q) ≤ L)
    (hb : 4*lg q ≤ b) (he : 4*b*(M*q) ≤ n*H)
    (hv : 8192*lg q ≤ v) (hv₁ : C*v ≤ q) (hv₂ : C*(2*(4*v*trials q)) ≤ q)
    (hd : 0 < D*H) (hd₁ : 16*(D*H) ≤ s) (hd₂ : C*(8*(D*H)) ≤ q)
    (hz : 512 ≤ Z) (hl : 2*(8*(D*H)) ≤ 2^l)
    (hR : 0 < R) (hR₁ : 512*R ≤ q) (hR₂ : 2048*C*R*(1+l) ≤ q) :
    varied E R := by
  let J := trim F (q^256) L
  obtain ⟨Y,K,w⟩ := decompose J D H s
  have hle : J ≤ cheap F (q^256) := sdiff_le
  have hF : J ≤ F := hle.trans (interior_le _ _)
  have hh : 4*b*J.edgeSet.ncard ≤ n*H*G.edgeSet.ncard := by
    refine (Nat.mul_le_mul_left _ ((Set.ncard_le_ncard (edgeSet_mono hF)).trans h.budget)).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ he
  obtain ⟨S,hs,B,hcost,hf⟩ := focus z h.orient h.low h.sparse
    (variety_basic h.large z.base h.cpos hr h.orient h.fits h.low h.hosts h.fees)
    h.fees (trim_light _ _ _) hle hh w (fun _ _ => ∅) (by simp)
  let a := (insidePairs E S).card
  have hq := h.large
  have hk := (span_profile hs).1
  have hC := h.cpos
  have hv₀ : 0 < v := lt_of_lt_of_le (by unfold lg; positivity) hv
  have hv' : v ≤ q := (Nat.le_mul_of_pos_left _ hC).trans hv₁
  have hvol := chunk_volume h.orient h.low hs
  have hkey := z.key hk hvol
  have h₁ : 512*R*((1+l)*S.card) + 32*2*(4*(a/Z)) ≤ (part G S).card := by
    have hu : a ≤ (part G S).card := card_le_card (by rw [←both_inside h.orient]; exact subset_union_left)
    have h₀ : 1024*R*((1+l)*S.card) ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
      exact (le_of_eq (by ring : 2*C*(1024*R*((1+l)*S.card)) =
        2048*C*R*(1+l)*S.card)).trans ((Nat.mul_le_mul_right _ hR₂).trans hvol)
    have hm : 512*(a/Z) ≤ a := (Nat.mul_le_mul_right _ hz).trans (Nat.mul_div_le _ _)
    linarith only [hu,h₀,hm]
  obtain ⟨A,ha,htest,hcover⟩ := scan_all (F := F) h.orient hs (by omega : 2 ≤ q)
    hv₀ hv' (le_refl 2) h.vals (fun i => (val_mono (w.sub.trans hle) i).trans
      (cheap_max _ _ _)) (h.floor hs hv₂) hd hd₁ (h.floor hs hd₂) w.sparse
    (hkey.2.1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) h₁
  let C₀ := bars F (q^256) ∪ hub F L
  refine wide h.large hR hR₁ (by positivity : 0 < (1+l)*S.card)
    h.orient h.fits h.hosts h.fees (C₀ ∪ B) A id ?_ htest ?_ ?_
  · have hw := seed_rate (u := 1) h.large (by decide) (by simpa using hv) hv'
      (h.order hs hv₁) h.fees
    rw [Nat.div_one] at hw
    have hh : 2*lg q ≤ q^32 := by
      refine (Nat.mul_le_mul (by omega : 2 ≤ q) (lg_of q (by omega))).trans ?_
      rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
    refine (Nat.mul_le_mul hh ha).trans ?_
    rw [←mul_assoc]
    refine (Nat.mul_le_mul hw (Nat.pow_le_pow_left hl _)).trans_eq ?_
    rw [mul_right_comm,←pow_mul,←pow_add,add_mul,one_mul]
  · intro f
    by_cases h' : ∃ i ∈ picture f, i ∈ C₀ ∪ B
    · exact Or.inl h'
    have hj := trimmed (D := q^256) (P := L) f
      (fun ⟨i,hi,hc⟩ => h' ⟨i,hi,mem_union_left _ hc⟩) S
    have h₀ := hf f hj (fun ⟨i,hi,hc⟩ => h' ⟨i,hi,(mem_union.mp hc).elim
      (fun h => mem_union_left _ (mem_union_left _ h)) (mem_union_right _ )⟩)
    exact Or.inr (hcover f (hj.mono hle) h₀.1)
  intro f
  have h₂ := Nat.mul_le_mul hb (capacity_add (picture f) C₀ B)
  rw [mul_add] at h₂
  have h₃ := h₂.trans (Nat.add_le_add (h.pruning z.toll hp ht f) (hcost f))
  linarith only [h₃]
end Quality

theorem root16 {n : ℕ} (h : 65536^16 ≤ n) :
    ∃ x : ℕ, 65536 ≤ x ∧ x^16 ≤ n ∧ n ≤ x^17 := by
  let P (a : ℕ) := a^16 ≤ n
  let x := Nat.findGreatest P n
  have h₁ : 65536 ≤ n := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans h
  have hx : 65536 ≤ x := Nat.le_findGreatest h₁ h
  have hx' : x^16 ≤ n := Nat.findGreatest_spec (P := P) h₁ h
  have h₂ : n ≤ (x+1)^16 := by
    by_contra! hh
    have h₃ := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans hh.le
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self x) h₃ hh.le
  refine ⟨x,hx,hx',h₂.trans ((Nat.pow_le_pow_left (show x+1 ≤ x*2 by omega) 16).trans ?_)⟩
  rw [mul_pow,pow_succ x 16]
  exact Nat.mul_le_mul_left _ hx

structure Scale (q u y z : ℕ) : Prop where
  big : 100000000 ≤ z
  zsmall : z^10000000000000 ≤ y
  ycap : y ≤ 2^z
  ymin : y^16 ≤ lg q
  ymax : lg q ≤ y^17
  umin : u^16 ≤ q
  umax : q ≤ u^17
  ample : (y^100)^(2*y^8) ≤ u

theorem lg_exists (k : ℕ) : ∀ᶠ q in atTop, k ≤ lg q := by
  filter_upwards [eventually_ge_atTop (2^k)] with q hq
  exact (Nat.le_log_of_pow_le (by decide) hq).trans (Nat.le_succ _)

theorem scales (k : ℕ) : ∀ᶠ q in atTop, ∃ u y z, k ≤ z ∧ Scale q u y z := by
  let N := 10000000000000
  obtain ⟨m,hm⟩ := eventually_atTop.mp (pow_slow (N*17) 2 (by decide))
  filter_upwards [eventually_ge_atTop (65536^16),lg_exists (65536^16),
      lg_exists (2^(k+m+100000000))] with q hq h₁ h₂
  obtain ⟨u,hu,hu',hu''⟩ := root16 hq
  obtain ⟨y,hy,hy',hy''⟩ := root16 h₁
  let z := lg (lg q)
  have hz : k+m+100000000 ≤ z := (Nat.le_log_of_pow_le (by decide) h₂).trans (Nat.le_succ _)
  have hl (a : ℕ) (ha : 0 < a) {b : ℕ} (hb : b < lg a) : 2^b ≤ a :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hb)).trans (Nat.pow_log_le_self 2 ha.ne')
  have hly : y ≤ lg q := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans hy'
  refine ⟨u,y,z,by omega,by omega,?_,hly.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,
    hy',hy'',hu',hu'',?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 17 ≠ 0)).mp
    rw [←pow_mul]
    exact (hm z (by omega)).trans ((hl _ (Nat.succ_pos _) (by change z / 2 < z; omega)).trans hy'')
  apply (Nat.pow_le_pow_iff_left (by decide : 17 ≠ 0)).mp
  rw [←pow_mul,←pow_mul]
  refine le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := y)).le _) ?_
  rw [←pow_mul]
  have he : y*(100*(2*y^8*17)) < y^16 := by
    rw [show y*(100*(2*y^8*17)) = 3400*y^9 by ring,
      show 16 = 7+9 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega : 3400 < y)
      (Nat.le_self_pow (by decide) y)) (by positivity)
  exact (hl q (by omega) (he.trans_le hy')).trans hu''

theorem coarse_div {n a : ℕ} (ha : 0 < a) (h : a ≤ n) : n ≤ 2*a*(n/a) := by
  have h₁ := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (n/a))
  have h₂ := Nat.le_mul_of_pos_right a ((Nat.le_div_iff_mul_le ha).mpr
    (by rwa [one_mul] : 1*a ≤ n))
  linarith only [h₁,h₂]

namespace Scale
variable {q u y z : ℕ} (w : Scale q u y z)
include w

theorem zy : z ≤ y := (Nat.le_self_pow (by decide : 10000000000000 ≠ 0) _).trans w.zsmall
theorem ybig : 100000000 ≤ y := w.big.trans w.zy
theorem yp : 0 < y := lt_of_lt_of_le (by decide) w.ybig

theorem yu {i : ℕ} (hi : i ≤ 1024) : y^i ≤ u := by
  refine le_trans (Nat.pow_le_pow_right w.yp ?_) ((pow_mul y 100 (2*y^8)).le.trans w.ample)
  have hh := w.ybig.trans (Nat.le_self_pow (by decide : 8 ≠ 0) y)
  omega

theorem yu' : y ≤ u := (pow_one y).symm.le.trans (w.yu (by decide))
theorem up : 0 < u := w.yp.trans_le w.yu'
theorem uq {i : ℕ} (hi : i ≤ 16) : u^i ≤ q := (Nat.pow_le_pow_right w.up hi).trans w.umin
theorem uq' : u ≤ q := (pow_one u).symm.le.trans (w.uq (by decide))
theorem yq {i : ℕ} (hi : i ≤ 1024) : y^i ≤ q := (w.yu hi).trans w.uq'
theorem yq' : y ≤ q := w.yu'.trans w.uq'
theorem qp : 0 < q := w.yp.trans_le w.yq'
theorem high : 64 ≤ q := (show 64 ≤ 100000000 by decide).trans (w.ybig.trans w.yq')
theorem low {i : ℕ} (hi : i ≤ 100000000) : i ≤ y := hi.trans w.ybig

theorem towers {i : ℕ} (hi : i ≤ 10000000000000) : z^i ≤ y :=
  (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) w.big : 0 < z) hi).trans w.zsmall

theorem rate_pos : 0 < q/y^32 := Nat.div_pos (w.yq (by decide)) (pow_pos w.yp _)

theorem floor_cost {M b : ℕ} (hm : M ≤ z) (hb : b ≤ y^18) :
    4*b*(M*q) ≤ q/y^32 * y^72 := by
  have h := coarse_div (pow_pos w.yp 32) (w.yq (by decide))
  refine (Nat.mul_le_mul (Nat.mul_le_mul (w.low (by decide : 4 ≤ 100000000)) hb)
    (Nat.mul_le_mul (hm.trans w.zy) h)).trans ?_
  rw [show y*y^18*(y*(2*y^32*(q/y^32))) = q/y^32 * (2*y^52) by ring]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (w.low (by decide))).trans
    (by rw [←pow_succ']; exact Nat.pow_le_pow_right w.yp (by decide)))

theorem tour {C : ℕ} (hc : C ≤ z) : q^(2048*C) ≤ 2^q := by
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le _).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul w.ymax (Nat.mul_le_mul (w.low (by decide)) (hc.trans w.zy))).trans ?_
  rw [←sq,←pow_add]
  exact w.yq (by decide)

theorem prices {C L b r P : ℕ} (hc : C ≤ z) (hb : b ≤ y^18)
    (hp : q ≤ P) (hp' : P ≤ q*y^50) (hl : 8*C*L ≤ q*P)
    (hr : r ≤ q) (hr' : q ≤ y^21*r) :
    Prices q C (y^72) (u^2) L b (q/y^32) (y^8) r P (2*y^8*(u^2)^2) := by
  have hy := w.yp
  have hu := w.up
  have h₀ : (u^2)^2 ≤ q := by rw [←pow_mul]; exact w.uq (by decide)
  have ht : b ≤ q := hb.trans (w.yq (by decide))
  have hq := w.qp
  refine ⟨w.high,by positivity,Nat.pos_of_mul_pos_left (hq.trans_le hr'),hq.trans_le hp,
    by positivity,w.rate_pos,ht.trans (Nat.le_self_pow (by decide) _),?_,w.tour hc,
    (w.low (by decide)).trans (Nat.le_self_pow (by decide) _),?_,hl,le_rfl,
    hr.trans (hp.trans (Nat.le_mul_of_pos_left _ (by decide))),?_⟩
  · exact (Nat.mul_le_mul ht h₀).trans (by rw [←sq]; exact Nat.pow_le_pow_right hq (by decide))
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (w.low (by decide)) (hc.trans w.zy))))
      (Nat.mul_le_mul (w.low (by decide)) w.ymax)).trans ?_
    rw [show y*y*y^8*(q/y^32)*(y*y^17)=y^28*(q/y^32) by ring]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy (by decide))).trans (Nat.mul_div_le _ _)
  have h₁ : 12*P ≤ y^100*r := by
    refine (Nat.mul_le_mul (w.low (by decide)) (hp'.trans (Nat.mul_le_mul_right _ hr'))).trans ?_
    rw [show y*(y^21*r*y^50)=y^72*r by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy (by decide))
  have h₂ : u * (2*y^8*(u^2)^2) ≤ P := by
    have ha : 2*y^8 ≤ u := (Nat.mul_le_mul_right _ (w.low (by decide))).trans
      (by rw [←pow_succ']; exact w.yu (by decide))
    refine (Nat.mul_le_mul_left u (Nat.mul_le_mul_right _ ha)).trans ?_
    rw [show u*(u*(u^2)^2)=u^6 by ring]
    exact (w.uq (by decide)).trans hp
  have h₃ := Nat.pow_le_pow_left h₁ (2*y^8)
  rw [mul_pow (y^100)] at h₃
  refine (Nat.mul_le_mul_right _ (h₃.trans (Nat.mul_le_mul_right _ w.ample))).trans ?_
  have hh := Nat.mul_le_mul_left (r^(2*y^8)*12) h₂
  linarith only [hh]
end Scale

section AtScale
variable [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W} {E : Finset (V × V)}
  {q C M D u y z : ℕ}

theorem diversity [Nonempty V] (w : Scale q u y z) (hc : C ≤ z) (hm : M ≤ z)
    (hd : 0 < D) (hd' : D ≤ y^18) (h : Ticket q C M (u^2) D E G F) :
    varied E (q/z^4) := by
  have hy := w.yp
  have hu := w.up
  have hz := w.big
  have hzp : 0 < z := by omega
  have hq := w.qp
  have cy := hc.trans w.zy
  have my := hm.trans w.zy
  have h₀ : q ≤ y^21*(q/y^20) := by
    refine (coarse_div (pow_pos hy 20) (w.yq (by decide))).trans ?_
    rw [pow_succ' y 20]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (w.low (by decide)))
  have h₁ : 8*C*(q^2*y^48) ≤ q*(q*y^50) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (w.low (by decide)) cy)).trans ?_
    exact le_of_eq (by ring)
  have h₂ : q ≤ q*y^50 := Nat.le_mul_of_pos_right _ (by positivity)
  have pr := w.prices hc (le_refl (y^18)) h₂ le_rfl h₁ (Nat.div_le_self _ (y^20)) h₀
  have h₃ : z^4 ≤ q := (w.towers (by decide)).trans w.yq'
  have h₄ : 8192*lg q ≤ q/y^32 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hy _)).mpr
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (w.low (by decide)) w.ymax)).trans ?_
    rw [←pow_succ',←pow_add]
    exact w.yq (by decide)
  have cap : D*y^72 ≤ y^90 := by
    refine (Nat.mul_le_mul_right _ hd').trans ?_
    rw [←pow_add]
  refine h.boost pr ?_ (by positivity) ?_ ?_ (w.floor_cost hm le_rfl)
    (v := q/y^32) h₄ ?_ ?_ (by positivity) ?_ ?_ ?_ (l := 100*z) ?_
    (Nat.div_pos h₃ (pow_pos hzp _)) ?_ ?_
  · rw [mul_right_comm _ (q/y^20)]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (Nat.mul_div_le _ _)
    refine (Nat.mul_le_mul (Nat.mul_le_mul (w.low (by decide)) cy) w.ymax).trans ?_
    rw [←sq,←pow_add]
    exact Nat.pow_le_pow_right hy (by decide)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (w.low (by decide)))
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (w.low (by decide)) my))
        (Nat.mul_le_mul (w.low (by decide)) w.ymax))) (Nat.mul_le_mul_right _ my)).trans ?_
    rw [show y*y^18*(y*y*q*(y*y^17))*(y*q)=q^2*y^40 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))
  · refine (Nat.mul_le_mul (w.low (by decide)) w.ymax).trans ?_
    rw [←pow_succ']
  · exact (Nat.mul_le_mul_right _ (cy.trans (Nat.le_self_pow (by decide) _))).trans
      (Nat.mul_div_le _ _)
  · unfold trials
    refine (Nat.mul_le_mul cy (Nat.mul_le_mul (w.low (by decide)) (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (w.low (by decide))) (Nat.mul_le_mul (w.low (by decide)) w.ymax)))).trans ?_
    rw [show y*(y*(y*(q/y^32)*(y*y^17)))=y^21*(q/y^32) by ring]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy (by decide))).trans (Nat.mul_div_le _ _)
  · refine (Nat.mul_le_mul (w.low (by decide)) cap).trans ?_
    rw [←pow_succ']
    exact (w.yu (by decide)).trans (Nat.le_self_pow (by decide) _)
  · refine (Nat.mul_le_mul cy (Nat.mul_le_mul (w.low (by decide)) cap)).trans ?_
    rw [←pow_succ',←pow_succ']
    exact w.yq (by decide)
  · exact (w.low (by decide)).trans (Nat.le_self_pow (by decide) _)
  · refine (Nat.mul_le_mul (w.low (by decide)) (Nat.mul_le_mul (w.low (by decide)) cap)).trans ?_
    rw [←pow_succ',←pow_succ',mul_comm 100,pow_mul]
    exact (Nat.pow_le_pow_right hy (by decide : 90+1+1 ≤ 100)).trans (Nat.pow_le_pow_left w.ycap _)
  · exact (Nat.mul_le_mul_right _ ((show 512 ≤ z by omega).trans
      (Nat.le_self_pow (by decide) _))).trans (Nat.mul_div_le _ _)
  · rw [mul_right_comm _ (q/z^4)]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (Nat.mul_div_le _ _)
    have h' : 1+100*z ≤ z*z := by nlinarith
    exact (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2048 ≤ z) hc) h').trans_eq (by ring)
end AtScale

/- The second use of focus. A frame cannot have too many edges described
by a short menu of small pools. Apply this to common-neighbour and degree tests. -/
section Pens

def centres (R : SimpleGraph V) (L : Finset V) := hits (fun i => ∀ x ∈ L, R.Adj x i)

theorem centre_mem {R : SimpleGraph V} {L : Finset V} {i : V} :
    i ∈ centres R L ↔ ∀ x ∈ L, R.Adj x i := hit_mem

def choices (J R : SimpleGraph V) (t : ℕ) (x : V) :=
  insert ∅ (insert (J.neighborFinset x) ((smalls (hops J x) t).image (centres R)))

theorem choices_bound {q t : ℕ} {J : SimpleGraph V} (R : SimpleGraph V)
    (hq : 64 ≤ q) (ht : 0 < t) (hj : ∀ x, val J x ≤ q^256) (x : V) :
    (choices J R t x).card ≤ (q^1024)^t := by
  have hp : 0 < q := by omega
  have h₁ : q^256+1 ≤ q^257 := by
    rw [pow_succ q 256]
    have hh := Nat.mul_le_mul_left (q^256) (show 2 ≤ q by omega)
    have := pow_pos hp 256
    omega
  have h₂ := smalls_bound (hops J x) (by positivity : 0 < (q^256+1)^3)
    ((hops_card hj x).trans (Nat.le_mul_of_pos_right _ ht))
  have h₃ : 3*(q^256+1)^3 ≤ q^800 := by
    refine (Nat.mul_le_mul (by omega : 3 ≤ q) (Nat.pow_le_pow_left h₁ 3)).trans ?_
    rw [←pow_mul,←pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  let X := (smalls (hops J x) t).image (centres R)
  have h₄ : X.card ≤ (q^800)^t := card_image_le.trans (h₂.trans (Nat.pow_le_pow_left h₃ _))
  have h₅ := card_insert_le (J.neighborFinset x) X
  have h₆ := card_insert_le (∅ : Finset V) (insert (J.neighborFinset x) X)
  have h₇ : 3*(q^800)^t ≤ (q^1024)^t := by
    refine (Nat.mul_le_mul_right _ (show 3 ≤ q by omega)).trans ?_
    rw [←pow_mul,←pow_succ',←pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  have h₈ : 0 < (q^800)^t := by positivity
  change (insert ∅ (insert (J.neighborFinset x) X)).card ≤ _
  omega

def pen (U : Finset V) (g : V → Finset V) :=
  U.biUnion (fun i => (g i).image (Prod.mk i))

omit [Fintype V] in
theorem pen_mem {U : Finset V} {g : V → Finset V} {i j : V} :
    (i,j) ∈ pen U g ↔ i ∈ U ∧ j ∈ g i := by
  simp [pen]

omit [Fintype V] in
theorem pen_bound {U A : Finset V} {g : V → Finset V} {T : ℕ}
    (h : ∀ x ∈ U, g x ≠ ∅ → x ∈ A ∧ (g x).card ≤ T) :
    (pen U g).card ≤ A.card*T := by
  let V₀ := sel U (fun x => g x ≠ ∅)
  have hm : V₀ ⊆ A := fun _ hx => (h _ (mem_sel.mp hx).1 (mem_sel.mp hx).2).1
  have hs : pen U g ⊆ pen V₀ g := by
    rintro ⟨i,j⟩ hi
    obtain ⟨h₁,h₂⟩ := pen_mem.mp hi
    exact pen_mem.mpr ⟨mem_sel.mpr ⟨h₁,nonempty_iff_ne_empty.mp ⟨_,h₂⟩⟩,h₂⟩
  exact (card_le_card hs).trans ((dict_bound V₀ (fun i => (g i).image (Prod.mk i)) T
    (fun i hi => card_image_le.trans (h _ (mem_sel.mp hi).1 (mem_sel.mp hi).2).2)).trans
    (Nat.mul_le_mul_right _ (card_le_card hm)))

def rich (J R : SimpleGraph V) (t N j : ℕ) (U : Finset V) (X : Finset (V × V)) :=
  ∀ g : V → Finset V, (∀ x ∈ U, g x ∈ choices J R t x) →
    2*(pen U g).card ≤ N → (X ∩ pen U g).card ≤ 2*j
end Pens

section Rich
variable {J R : SimpleGraph V} {q L t P Q a r : ℕ} {U : Finset V}

def flagSet (J R : SimpleGraph V) (t Q a : ℕ) (U : Finset V) :=
  hits (fun X : Finset (V × V) => X ⊆ part J U ∧ X.card = a ∧
    ¬ rich J R t (Q*(a/64)) (a/64) U (both X))

omit [Fintype V] in
theorem both_inter {X Y : Finset (V × V)} :
    (both X ∩ Y).card ≤ 2*(X ∩ both Y).card := by
  have hh : both X ∩ Y ⊆ both (X ∩ both Y) := by
    rintro ⟨i,j⟩ h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    exact mem_both.mpr ((mem_both.mp h₁).imp (fun he => mem_inter.mpr ⟨he,
      mem_both.mpr (Or.inl h₂)⟩) (fun he => mem_inter.mpr ⟨he,mem_both.mpr (Or.inr h₂)⟩))
  rw [two_mul]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem flag_count (hq : 64 ≤ q) (ht : 0 < t) (hj : ∀ x, val J x ≤ q^256)
    (hp : 0 < P) (hQ : 0 < Q) (h : (part J U).card ≤ P*(a-a/64)) :
    (flagSet J R t Q a U).card ≤ ((q^1024)^t)^U.card * ((3*P)^(a-a/64)*(3*Q)^(a/64)) := by
  obtain ⟨A,ha,hA⟩ := arrangements U (choices J R t) (fun _ => ∅)
    (fun x _ => choices_bound R hq ht hj x)
  let j := a/64
  let M := sel A (fun g => 2*(pen U g).card ≤ Q*j)
  let T (g : V → Finset V) := strike (part J U) a j (fun _ => both (pen U g))
  have hs : flagSet J R t Q a U ⊆ M.biUnion T := by
    intro X hx
    obtain ⟨he,hc,hb⟩ := hit_mem.mp hx
    unfold rich at hb
    push Not at hb
    obtain ⟨f,hf,ht',hn⟩ := hb
    obtain ⟨g,hg,hg'⟩ := hA _ hf
    have hh : pen U g = pen U f := by
      ext ⟨x,y⟩
      rw [pen_mem,pen_mem]
      exact and_congr_right (fun h => by rw [hg' x h])
    rw [←hh] at ht' hn
    have h₀ : j ≤ (X ∩ both (pen U g)).card := by
      have h' := hn.trans_le both_inter
      unfold j
      omega
    obtain ⟨B,hb,hc'⟩ := exists_subset_card_eq h₀
    exact mem_biUnion.mpr ⟨g,mem_sel.mpr ⟨hg,ht'⟩,strike_mem he hc
      ⟨B,hb.trans inter_subset_left,hc',hb.trans inter_subset_right⟩⟩
  refine (card_le_card hs).trans ((dict_bound _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ ((card_le_card (show M ⊆ A from
      fun _ h => (mem_sel.mp h).1)).trans ha)))
  intro g hg
  refine strike_bound _ hp hQ h (fun _ _ => ?_)
  refine (card_union_le _ _).trans ?_
  have h₁ := (mem_sel.mp hg).2
  rw [two_mul] at h₁
  exact (Nat.add_le_add_left card_image_le _).trans h₁

theorem penalty {u y z e b : ℕ} (w : Scale q u y z)
    (hb : 128*(e+6) ≤ b) :
    (24*(q*z^e))^128*(24*(q/z^b)) ≤ (q/z^4)^128*(24*(q*z^e)) := by
  have hz := w.big
  have hp : 0 < z := by omega
  have h₁ := coarse_div (pow_pos hp 4) ((w.towers (by decide)).trans w.yq')
  have h₂ : 24*(q*z^e) ≤ z^(e+6)*(q/z^4) := by
    refine (Nat.mul_le_mul_right _ (show 24 ≤ z by omega)).trans ?_
    refine (Nat.mul_le_mul_left z (Nat.mul_le_mul_right _ h₁)).trans ?_
    refine (Nat.mul_le_mul_left z (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (show 2 ≤ z by omega))))).trans_eq ?_
    rw [pow_add z e]
    ring
  have h₃ := Nat.pow_le_pow_left h₂ 128
  rw [mul_pow (z^(e+6)),←pow_mul,mul_comm (e+6)] at h₃
  have h₄ := (Nat.mul_le_mul_right (q/z^b) (Nat.pow_le_pow_right hp hb)).trans
    ((Nat.mul_div_le _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
  refine (Nat.mul_le_mul_right _ h₃).trans ?_
  linarith only [Nat.mul_le_mul_left (24*(q/z^4)^128) h₄]

theorem flag_price {u y z C e b : ℕ} (w : Scale q u y z) (hc : C ≤ z)
    (hl : lightSide J L) (hL : 8*C*L ≤ q*(q*z^e)) (hj : ∀ x, val J x ≤ q^256)
    (hb : 128*(e+6) ≤ b) (hb' : b ≤ 10000000000000) (R : SimpleGraph V)
    (hu : 0 < U.card) (h : q*U.card ≤ 2*C*a) :
    4^a*(flagSet J R (y^3) (q/z^b) a U).card ≤ (q/z^4)^a := by
  have hy := w.yp
  have hq := w.qp
  have hz := w.big
  have hp : 0 < z := by omega
  have hc' := hc.trans w.zy
  have hc₀ : 0 < C := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero,zero_mul] at h
    exact not_lt.mpr h (by positivity)
  have ha : 64 ≤ a := by
    have hh : 2*C*64 ≤ q := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul (w.low (by decide)) hc')
        (w.low (by decide))).trans ?_
      rw [←sq,←pow_succ]; exact w.yq (by decide)
    exact Nat.le_of_mul_le_mul_left (hh.trans ((Nat.le_mul_of_pos_right q hu).trans h)) (by positivity)
  let P := q*z^e
  have h₀ : (part J U).card ≤ P*(a-a/64) := by
    refine (side_price hl _).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*C by positivity)
    have hs := (Nat.mul_le_mul_right U.card hL).trans ((le_of_eq
      (by unfold P; ac_rfl : q*(q*z^e)*U.card = P*(q*U.card))).trans (Nat.mul_le_mul_left P h))
    linarith only [hs,Nat.mul_le_mul_left (2*C*P) (show a ≤ 2*(a-a/64) by omega)]
  have h₁ : ((q^1024)^(y^3))^U.card ≤ 2^a := by
    rw [←pow_mul,←pow_mul]
    have hh : 2048*(C*y^3) ≤ y^5 := by
      refine (Nat.mul_le_mul (w.low (by decide)) (Nat.mul_le_mul_right _ hc')).trans_eq ?_
      ring
    have he : q^(2048*(C*y^3)) ≤ 2^q := by
      refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le _).trans ?_
      rw [←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      refine (Nat.mul_le_mul w.ymax hh).trans ?_
      rw [←pow_add]
      exact w.yq (by decide)
    exact leak_price (C := C*y^3) (by linarith only [Nat.mul_le_mul_left (y^3) h]) hq he
  have h₂ : q/z^4 ≤ 24*P := (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_right q
    (pow_pos hp e)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have h₃ := flag_count (R := R) w.high (pow_pos hy 3) hj (by unfold P; positivity)
    (Nat.div_pos ((w.towers hb').trans w.yq') (pow_pos hp b)) h₀
  refine (Nat.mul_le_mul_left _ h₃).trans ?_
  rw [←mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4^a) h₁)).trans ?_
  rw [←mul_pow]
  have hm := coarse_div (by decide : 0 < 64) ha
  refine (le_of_eq ?_).trans (swap_price (by positivity : 0 < 24*(q*z^e))
    hm (Nat.div_le_self _ _) h₂ (penalty w hb))
  unfold P
  rw [show 24*(q*z^e)=4*2*(3*(q*z^e)) by ring,show 24*(q/z^b)=4*2*(3*(q/z^b)) by ring,
    mul_pow (4*2) (3*(q*z^e)),mul_pow (4*2) (3*(q/z^b)),mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel (Nat.div_le_self _ _)]
end Rich

section Pay
variable [Fintype W] {G : SimpleGraph V} {J R : SimpleGraph W}
  {S A : Finset V} {f : V → W} {N j t : ℕ}

theorem rich.pay [Nonempty V] (r : rich J R t N j (S.image f) (relabel (part G S) f))
    (hf : Function.Injective f) (ha : A ⊆ S)
    (X : V → Finset W) (hX : ∀ i ∈ A, X i ∈ choices J R t (f i))
    (hc : 2*(∑ i ∈ A, (X i).card) ≤ N)
    (Y : V → Finset V)
    (hy : ∀ i ∈ A, ∀ k ∈ Y i, G.Adj i k ∧ k ∈ S ∧ f k ∈ X i) :
    ∑ i ∈ A, (Y i).card ≤ 2*j := by
  let g (x : W) := if x ∈ A.image f then X (Function.invFun f x) else ∅
  have he (i) (hi : i ∈ A) : g (f i) = X i := by
    unfold g
    rw [if_pos (mem_image_of_mem _ hi),Function.leftInverse_invFun hf i]
  have h₀ (x) (_ : x ∈ S.image f) : g x ∈ choices J R t x := by
    by_cases hx : x ∈ A.image f
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [he i hi]; exact hX i hi
    rw [show g x = ∅ from if_neg hx]; exact mem_insert_self _ _
  have h₁ : 2*(pen (S.image f) g).card ≤ N := by
    have hs : pen (S.image f) g ⊆ pen (A.image f) g := by
      rintro ⟨x,y⟩ h
      obtain ⟨_,hy⟩ := pen_mem.mp h
      by_cases hx : x ∈ A.image f
      · exact pen_mem.mpr ⟨hx,hy⟩
      rw [show g x = ∅ from if_neg hx] at hy
      exact False.elim (notMem_empty _ hy)
    refine le_trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)) ?_
    rw [sum_image hf.injOn]
    refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) hc
    intro i hi
    rw [he _ hi]
    exact card_image_le
  refine (project_card hf.injOn ha _ ?_).trans (r g h₀ h₁)
  intro i hi k hk
  obtain ⟨ha',hs,hg⟩ := hy _ hi _ hk
  exact ⟨hs,mem_inter.mpr ⟨mem_relabel.mpr ⟨_,_,mem_part.mpr ⟨ha',ha hi,hs⟩,rfl,rfl⟩,
    pen_mem.mpr ⟨mem_image_of_mem _ (ha hi),by rw [he _ hi]; exact hg⟩⟩⟩

def robust (R : SimpleGraph W) (t T : ℕ) (L : Finset W) :=
  ∀ B ⊆ L, B.Nonempty → B.card ≤ t → T ≤ (centres R B).card

theorem rich.tuples [Nonempty V] {T u n : ℕ} {g : V → W} {U : Finset V}
    {P B : W → Prop} (r : rich J R t N j (S.image f) (relabel (part G S) f))
    (hf : Function.Injective f) (ha : A ⊆ S) (hle : R ≤ J)
    (had : sends G J S f) (hS : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S)
    (ht : 2 ≤ u) (hu : 2*t ≤ u) (hc : 2*S.card*T ≤ N)
    (hcheck : ∀ i ∈ S, checks G R P n u f U i) (he : ∀ i ∈ U, g i = f i)
    (hbad : ∀ i ∈ A, ¬ robust R t T (roster G R B n u U g i)) :
    ∑ i ∈ A, val G i ≤ 4*j := by
  have pick (i : V) : ∃ L : Finset W, L.card ≤ t ∧ (i ∈ A →
      L ⊆ roster G R B n u U g i ∧ (centres R L).card ≤ T) := by
    by_cases hi : i ∈ A
    · have h₁ := hbad i hi
      unfold robust at h₁
      push Not at h₁
      obtain ⟨L,hL,_,hl,hT⟩ := h₁
      exact ⟨L,hl,fun _ => ⟨hL,hT.le⟩⟩
    exact ⟨∅,by simp,fun h => (hi h).elim⟩
  choose L hL using pick
  have h₁ (i) (hi : i ∈ A) : centres R (L i) ∈ choices J R t (f i) := by
    refine mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ (mem_smalls.mpr ⟨?_,(hL i).1⟩)))
    intro x hx
    have h₂ := (hcheck _ (ha hi)).roster he (((hL i).2 hi).1 hx)
    by_contra hn
    have hh : G.neighborFinset i ⊆ miss G R f i x := by
      intro k hk
      have h₀ := (mem_neighborFinset _ _ _).mp hk
      exact mem_sel.mpr ⟨hk,fun h => hn (mem_biUnion.mpr ⟨f i,mem_insert_self _ _,
        mem_biUnion.mpr ⟨f k,mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr
          (had.2 _ (ha hi) _ (hS _ (ha hi) _ h₀) h₀)),mem_insert_of_mem
            ((mem_neighborFinset _ _ _).mpr (hle h.symm))⟩⟩)⟩
    have hh' := card_le_card hh
    rw [card_neighborFinset_eq_degree,←val_eq] at hh'
    exact not_lt.mpr (hh'.trans (Nat.le_mul_of_pos_left _ (by omega))) h₂
  have h₂ : 2*(∑ i ∈ A, (centres R (L i)).card) ≤ N := by
    refine (Nat.mul_le_mul_left _ (sum_le_sum (fun i hi => ((hL i).2 hi).2))).trans ?_
    rw [sum_const,smul_eq_mul,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card ha))).trans hc
  have h₃ := r.pay hf ha (fun i => centres R (L i)) h₁ h₂
    (fun i => witnesses G R f i (L i)) (fun i hi k hk =>
      ⟨(witness_mem.mp hk).1,hS _ (ha hi) _ (witness_mem.mp hk).1,
        centre_mem.mpr (witness_mem.mp hk).2⟩)
  have h₄ := sum_le_sum (fun i hi => (hcheck _ (ha hi)).common he
    ((hL i).2 hi).1 ht ((Nat.mul_le_mul_left _ (hL i).1).trans hu))
  rw [←mul_sum] at h₄
  omega

theorem rich.volume [Nonempty V] {L : ℕ}
    (r : rich J R t N j (S.image f) (relabel (part G S) f))
    (hf : Function.Injective f) (ha : A ⊆ S) (had : sends G J S f)
    (hS : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S)
    (hc : 2*A.card*L ≤ N) (hv : ∀ i ∈ A, val J (f i) ≤ L) :
    ∑ i ∈ A, val G i ≤ 2*j := by
  have hh (i) (hi : i ∈ A) : (J.neighborFinset (f i)).card ≤ L := by
    rw [card_neighborFinset_eq_degree,←val_eq]; exact hv _ hi
  have h₁ := Nat.mul_le_mul_left 2 (sum_le_sum hh)
  rw [sum_const,smul_eq_mul,←mul_assoc] at h₁
  have h₂ := r.pay hf ha (fun i => J.neighborFinset (f i))
    (fun i _ => mem_insert_of_mem (mem_insert_self _ _)) (h₁.trans hc)
    (fun i => G.neighborFinset i) (fun i hi k hk => by
      have h₀ := (mem_neighborFinset _ _ _).mp hk
      have h₃ := hS _ (ha hi) _ h₀
      exact ⟨h₀,h₃,(mem_neighborFinset _ _ _).mpr (had.2 _ (ha hi) _ h₃ h₀)⟩)
  simpa only [card_neighborFinset_eq_degree,←val_eq] using h₂

omit [Fintype W] in
theorem near_val (G : SimpleGraph V) (A : Finset V) (i : V) :
    (near G A i).card ≤ val G i := by
  rw [val_eq,←card_neighborFinset_eq_degree]
  exact card_le_card fun _ h => (mem_neighborFinset _ _ _).mpr (mem_sel.mp h).2

theorem absent {P : W → Prop} {n u : ℕ} {U X : Finset V} {g : V → W}
    (hcheck : ∀ i ∈ S, checks G R P n u f U i) (he : ∀ i ∈ U, g i = f i)
    (hu : 2 ≤ u) (ha : A ⊆ S) (hp : ∀ i ∈ S, 0 < val G i)
    (hx : ∀ i ∈ A, ∀ k, G.Adj i k → ¬ P (f k) → k ∈ X)
    (hA : ∀ i ∈ A, ¬ present G P U g i) :
    ∑ i ∈ A, val G i ≤ 2*∑ i ∈ X, val G i := by
  have hh (i) (hi : i ∈ A) : val G i ≤ 2*(near G X i).card := by
    have h₀ := (hcheck i (ha hi)).present (hp _ (ha hi)) he (hA _ hi)
    have hl : G.neighborFinset i ⊆ flag G P f i ∪ near G X i := by
      intro k hk
      have h₁ := (mem_neighborFinset _ _ _).mp hk
      exact mem_union.mpr (by
        by_cases h : P (f k)
        · exact Or.inl (mem_sel.mpr ⟨hk,h⟩)
        exact Or.inr (mem_sel.mpr ⟨hx _ hi _ h₁ h,h₁⟩))
    have h₂ := (card_le_card hl).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree,←val_eq] at h₂
    have := Nat.mul_le_mul_right (flag G P f i).card hu
    omega
  refine (sum_le_sum hh).trans ?_
  rw [←mul_sum,near_sum]
  exact Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => near_val G A i))

omit [Fintype W] in
theorem present_low {P B : W → Prop} {U : Finset V} {g : V → W}
    (had : sends G J S f) (hu : U ⊆ S) (he : ∀ i ∈ U, g i = f i)
    (h : ∀ x y, J.Adj x y → P y → B x) {i : V} (hi : i ∈ S)
    (hp : present G P U g i) : B (f i) := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hk
  obtain ⟨ha,hb⟩ := mem_sel.mp h₁
  rw [he k h₂] at hb
  exact h _ _ (had.2 _ hi _ (hu h₂) ((mem_neighborFinset _ _ _).mp ha)) hb
end Pay

/- A single interface for the two final degree regimes. The seed forces
many matched lists with large common neighbourhoods. Covering a small fraction
of those lists in full traps every extension, not merely a representative. -/
section Stage
variable [Fintype W] {G : SimpleGraph V} {F J R : SimpleGraph W} {P : W → Prop}
  {S : Finset V} {q z d b : ℕ} {f : V → W}

structure Stage (q z d b : ℕ) (G : SimpleGraph V) (F J : SimpleGraph W) (P : W → Prop) : Prop where
  small : d ≤ 8000
  width : b ≤ 5000000
  large : 128*(d+4+6) ≤ b
  side : lightSide G (q*z^d)
  apart : ∀ i j x, val G i ≤ q*z^d → G.Adj i j → ¬ P x → q*z^(b+d+8) ≤ val G j
  cap : ∀ x, ¬ P x → val F x ≤ q^2*z^(d+2)
  major : ∀ i x, q*z^d < val G i → P x → q^2*z^(d+2) < val F x
  sub : J ≤ cheap F (q^256)
  minor : ∀ x y, J.Adj x y → P y → val F x ≤ q^2*z^(d+2)
  prune : ∃ B : Finset (W × W),
    (∀ h : G.Copy F, 64*(picture h ∩ B).card ≤ G.edgeSet.ncard) ∧
    (∀ h : G.Copy F, (¬∃ i ∈ picture h, i ∈ B) →
      ∀ S, sends G J S h ∧ (¬∃ i ∈ picture h, i ∈ bars F (q^256)))

theorem Stage.light (h : Stage q z d b G F J P) : lightSide J (q^2*z^(d+2)) := by
  have h' := h.sub.trans (interior_le _ _)
  intro i j e
  by_cases hp : P j
  · exact Or.inl ((val_mono h' i).trans (h.minor _ _ e hp))
  exact Or.inr ((val_mono h' j).trans (h.cap _ hp))

theorem sum_chunk {E : Finset (V × V)} (o : Orient G E) (hs : S ∈ chunks E) :
    ∑ i ∈ S, val G i ≤ 2*(insidePairs E S).card := by
  have hh : ∑ i ∈ S, (G.neighborFinset i).card ≤ (part G S).card := by
    refine project_card (f := id) Function.injective_id.injOn Subset.rfl _ ?_
    intro i hi j hj
    have he := (mem_neighborFinset _ _ _).mp hj
    have h' := (mem_chunks.mp hs).2.2 _ hi _ (o.1.mpr he)
    exact ⟨h',mem_part.mpr ⟨he,hi,h'⟩⟩
  simp only [card_neighborFinset_eq_degree,←val_eq] at hh
  rw [←both_inside o] at hh
  rw [two_mul]
  exact hh.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem no_flags {u y C a : ℕ} (w : Scale q u y z) (hc : C ≤ z)
    (h : Stage q z d b G F J P) (hs : 0 < S.card) (hk : q*S.card ≤ 2*C*a)
    (hv : (∑ i ∈ S, val G i) ≤ 2*a) :
    ∃ X ⊆ S, (∀ i ∈ X, val J (f i) ≤ q^2*z^(d+2)) ∧
      2*X.card*(q^2*z^(d+2)) ≤ q/z^b*(a/64) ∧
      (∀ i ∈ S, val G i ≤ q*z^d → ∀ k ∈ S, G.Adj i k → ¬P (f k) → k ∈ X) := by
  let X := sel S (fun i => ¬ P (f i) ∧ q*z^(b+d+8) ≤ val G i)
  have hx : X ⊆ S := fun _ h => (mem_sel.mp h).1
  refine ⟨X,hx,fun i hi => (val_mono (h.sub.trans (interior_le _ _)) _).trans
    (h.cap _ (mem_sel.mp hi).2.1),?_,fun i _ hi k hk e hn =>
    mem_sel.mpr ⟨hk,hn,h.apart _ _ _ hi e hn⟩⟩
  have h₁ := (sum_le_sum (fun i (hi : i ∈ X) => (mem_sel.mp hi).2.2)).trans
    ((sum_le_sum_of_subset hx).trans hv)
  rw [sum_const,smul_eq_mul] at h₁
  have hp := w.qp
  have hz := w.big
  have hz' : 0 < z := by omega
  have h₂ := coarse_div (pow_pos hz' b) ((w.towers (h.width.trans (by decide))).trans w.yq')
  have h₄ : 64 ≤ a := by
    have h₀ : 2*C*64 ≤ q := (Nat.mul_le_mul (Nat.mul_le_mul (w.low (by decide)) (hc.trans w.zy))
      (w.low (by decide))).trans (by rw [←sq,←pow_succ]; exact w.yq (by decide))
    by_cases hm : C = 0
    · rw [hm,mul_zero,zero_mul] at hk; exact (not_lt.mpr hk (by positivity)).elim
    exact Nat.le_of_mul_le_mul_left (h₀.trans ((Nat.le_mul_of_pos_right q hs).trans hk)) (by positivity)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z^(b+d+8) by positivity)
  have h₅ : 1024*z^(d+2) ≤ z^(d+8) := by
    rw [show d+8=d+2+6 by omega,pow_add z (d+2),mul_comm 1024]
    exact Nat.mul_le_mul_left _ ((show 1024 ≤ z by omega).trans (Nat.le_self_pow (by decide) _))
  have h₆ : 512*q*z^(d+2) ≤ z^(b+d+8)*(q/z^b) := by
    rw [show b+d+8=b+(d+8) by omega,pow_add z b]
    linarith only [Nat.mul_le_mul_left (512*z^(d+2)) h₂,Nat.mul_le_mul_left (z^b*(q/z^b)) h₅]
  have h₇ := coarse_div (by decide : 0 < 64) h₄
  linarith only [Nat.mul_le_mul_left (2*q*z^(d+2)) h₁,
    Nat.mul_le_mul_left (4*q*z^(d+2)) h₇,Nat.mul_le_mul_right (a/64) h₆]

variable {u y C a : ℕ} {U : Finset V} {g : V → W}

omit [Fintype V] in
theorem enough_pen (w : Scale q u y z) (hc : C ≤ z) (hb : b ≤ 5000000)
    (hs : 0 < S.card) (hk : q*S.card ≤ 2*C*a) :
    2*S.card*(q^2/z^(b+3)) ≤ q/z^b*(a/64) := by
  have hz := w.big
  have hz' : 0 < z := by omega
  have h₁ := coarse_div (pow_pos hz' b) ((w.towers (hb.trans (by decide))).trans w.yq')
  have h₂ : 64 ≤ a := by
    have h₀ : 2*C*64 ≤ q := (Nat.mul_le_mul (Nat.mul_le_mul (w.low (by decide)) (hc.trans w.zy))
      (w.low (by decide))).trans (by rw [←sq,←pow_succ]; exact w.yq (by decide))
    have hp := w.qp
    by_cases hm : C = 0
    · rw [hm,mul_zero,zero_mul] at hk; exact (not_lt.mpr hk (by positivity)).elim
    exact Nat.le_of_mul_le_mul_left (h₀.trans ((Nat.le_mul_of_pos_right q hs).trans hk)) (by positivity)
  have h₃ : 1024*C ≤ z^3 := (Nat.mul_le_mul (show 1024 ≤ z by omega) hc).trans
    (by rw [←sq]; exact Nat.pow_le_pow_right hz' (by decide))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hz' (b+3))
  rw [←mul_assoc, mul_comm _ (2*S.card),mul_assoc, ←mul_assoc _ (_/_)]
  calc
    _ ≤ 2*S.card*q^2 := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ 4*C*q*a := by linarith only [Nat.mul_le_mul_left (2*q) hk]
    _ ≤ 8*C*(z^b*(q/z^b))*a := by linarith only [Nat.mul_le_mul_left (4*C*a) h₁]
    _ ≤ 1024*C*(z^b*(q/z^b))*(a/64) := by
      linarith only [Nat.mul_le_mul_left (8*C*(z^b*(q/z^b))) (coarse_div (by decide) h₂)]
    _ ≤ _ := by rw [pow_add]; linarith only [Nat.mul_le_mul_left (z^b*(q/z^b)*(a/64)) h₃]

theorem lost_cheap {A : Finset V}
    (he : ∀ j ∈ U, g j = f j)
    (hm : q/y^32*(∑ i ∈ S, (runoff G R f i ∩ U).card) ≤ 4*(4*(a/y^8)))
    (ha : A ⊆ S) {B : W → Prop} (hf : ∀ i ∈ A, B (f i))
    (hl : ∀ i ∈ A, f i ∉ roster G R B (q/y^32) (y^4) U g i) :
    y^4*(∑ i ∈ A, val G i) ≤ 64*a := by
  have h := missed_cost he hm ha hf hl
  refine (Nat.mul_le_mul_left _ h).trans ?_
  have h₁ := Nat.mul_div_le a (y^8)
  rw [show y^8=y^4*y^4 by ring] at h₁ ⊢
  linarith only [h₁]

def room (G : SimpleGraph V) (F R : SimpleGraph W) (q z d y : ℕ)
    (U : Finset V) (g : V → W) (i : V) :=
  roster G R (fun x => val F x ≤ q^2*z^(d+2)) (q/y^32) (y^4) U g i

theorem roles [Nonempty V] (w : Scale q u y z) (hc : C ≤ z)
    (h : Stage q z d b G F J P) (hs : 0 < S.card) (hk : q*S.card ≤ 2*C*a)
    (hv : (∑ i ∈ S, val G i) ≤ 2*a) (ha : a ≤ (part G S).card)
    (hp : ∀ i ∈ S, 0 < val G i) (hS : ∀ i ∈ S, ∀ j, G.Adj i j → j ∈ S)
    (hle : R ≤ J) (hf : Function.Injective f) (had : sends G J S f)
    (r : rich J R (y^3) (q/z^b*(a/64)) (a/64) (S.image f) (relabel (part G S) f))
    (hu : U ⊆ S) (he : ∀ j ∈ U, g j = f j)
    (hr : ∀ i ∈ S, checks G R P (q/y^32) (y^4) f U i)
    (hm : q/y^32*(∑ i ∈ S, (runoff G R f i ∩ U).card) ≤ 4*(4*(a/y^8))) :
    ∃ Y ⊆ S, a ≤ 4*(q*z^d)*Y.card ∧
      ∀ i ∈ Y, present G P U g i ∧ f i ∈ room G F R q z d y U g i ∧
        robust R (y^3) (q^2/z^(b+3)) (room G F R q z d y U g i) := by
  let L := room G F R q z d y U g
  let A := sel S (fun i => val G i ≤ q*z^d ∧ ¬ present G P U g i)
  let B := sel S (fun i => ¬ robust R (y^3) (q^2/z^(b+3)) (L i))
  let H := sel S (fun i => present G P U g i ∧ f i ∉ L i)
  let Y := sel S (fun i => val G i ≤ q*z^d ∧ present G P U g i ∧ f i ∈ L i ∧
    robust R (y^3) (q^2/z^(b+3)) (L i))
  refine ⟨Y, fun _ hi => (mem_sel.mp hi).1, ?_, fun _ hi => (mem_sel.mp hi).2.2⟩
  have h₀ : part G ((((S \ A) \ B) \ H) \ Y) = ∅ := by
    have hi (i) (h₁ : i ∈ (((S \ A) \ B) \ H) \ Y) (hl : val G i ≤ q*z^d) : False := by
      simp only [Finset.mem_sdiff,A,B,H,Y,mem_sel] at h₁
      tauto
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j⟩ hij
    obtain ⟨e,hai,haj⟩ := mem_part.mp hij
    exact (h.side e).elim (hi i hai) (hi j haj)
  have hy : 2 ≤ y := w.low (by decide)
  have h₄ := hy.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  obtain ⟨X,hx,hj,hx',hE⟩ := no_flags (f:=f) w hc h hs hk hv
  have hx'' := r.volume hf hx had hS hx' hj
  have hA := absent (A:=A) hr he h₄ (fun _ hi => (mem_sel.mp hi).1) hp
    (fun i hi j e hn => hE i (mem_sel.mp hi).1 (mem_sel.mp hi).2.1 j
      (hS i (mem_sel.mp hi).1 j e) e hn) (fun _ hi => (mem_sel.mp hi).2.2)
  have hB := r.tuples (A:=B) (B:=fun x => val F x ≤ q^2*z^(d+2)) hf
    (fun _ hi => (mem_sel.mp hi).1) hle had hS h₄
    (by rw [pow_succ y 3,mul_comm 2]; exact Nat.mul_le_mul_left _ hy)
    (enough_pen w hc h.width hs hk) hr he (fun _ hi => (mem_sel.mp hi).2)
  have hH := lost_cheap (A:=H) (B:=fun x => val F x ≤ q^2*z^(d+2)) he hm
    (fun _ hi => (mem_sel.mp hi).1)
    (fun _ hi => present_low had hu he h.minor (mem_sel.mp hi).1 (mem_sel.mp hi).2.1)
    (fun _ hi => (mem_sel.mp hi).2.2)
  have hH' := (Nat.mul_le_mul_right _ ((w.low (by decide : 1024 ≤ 100000000)).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _))).trans hH
  have hY := sum_le_sum (fun i (hi : i ∈ Y) => (mem_sel.mp hi).2.1)
  rw [sum_const,smul_eq_mul,mul_comm] at hY
  have h₁ := remove_cost G (((S \ A) \ B) \ H) Y
  rw [h₀,card_empty] at h₁
  have h₂ := remove_cost G ((S \ A) \ B) H
  have h₃ := remove_cost G (S \ A) B
  have h₅ := remove_cost G S A
  rw [mul_assoc 4]
  omega

theorem thin_charge (w : Scale q u y z) (hc : C ≤ z)
    (hd : d ≤ 8000) : 8*C*(q*z^d) ≤ q*y := by
  have hz := w.big
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 8 ≤ z by omega) hc) (Nat.le_refl (z^d))
  rw [←sq, ←pow_add] at h
  linarith only [Nat.mul_le_mul_left q (h.trans (w.towers (by omega)))]

def shade (F : SimpleGraph W) (P : W → Prop) (T : Finset W) :=
  sel (arcs F) (fun e => e.1 ∈ T ∧ P e.2)

theorem spent (w : Scale q u y z) (hc : C ≤ z)
    (h : Stage q z d b G F J P) {Y T : Finset V} (ha : 0 < a)
    (hmin : ∀ i ∈ S, q ≤ C*val G i)
    (hy : Y ⊆ S) (hv : a ≤ 4*(q*z^d)*Y.card)
    (hp : ∀ i ∈ Y, present G P U g i) (ht : T ⊆ Y) (hk : Y.card ≤ y*T.card)
    (hu : U ⊆ S) (f' : G.Copy F) (had : sends G J S f') (he : ∀ j ∈ U, g j = f' j)
    (hm : q/y^32*(∑ i ∈ S, (runoff G R (⇑f') i ∩ U).card) ≤ 4*(4*(a/y^8)))
    {X : Finset W} (hx : ∀ i ∈ T, room G F R q z d y U g i ⊆ X) :
    ∃ j ∈ picture f', j ∈ shade F P X := by
  by_contra hn
  have h₁ (i) (hi : i ∈ T) : f' i ∉ room G F R q z d y U g i := by
    intro hr
    obtain ⟨j,hj⟩ := hp i (ht hi)
    obtain ⟨hj',hj''⟩ := mem_inter.mp hj
    have h' := (mem_neighborFinset _ _ _).mp (mem_sel.mp hj').1
    have hl := (mem_sel.mp hj').2
    rw [he j hj''] at hl
    exact hn ⟨(f' i,f' j),mem_relabel.mpr ⟨_,_,mem_arcs.mpr h',rfl,rfl⟩,
      mem_sel.mpr ⟨mem_arcs.mpr (f'.toHom.map_adj h'),hx _ hi hr,hl⟩⟩
  have h₂ := lost_cheap (A:=T) (B:=fun x => val F x ≤ q^2*z^(d+2)) he hm
    (ht.trans hy) (fun _ hi => present_low had hu he h.minor (hy (ht hi)) (hp _ (ht hi))) h₁
  have h₃ := sum_le_sum (fun i (hi : i ∈ T) => hmin i (hy (ht hi)))
  rw [sum_const,smul_eq_mul,←mul_sum] at h₃
  have h₄ : 0 < T.card := Nat.pos_of_mul_pos_left ((Nat.pos_of_mul_pos_left
    (ha.trans_le hv)).trans_le hk)
  have h₅ := thin_charge w hc h.small
  have h₆ : 32 * y^2 < y^4 := by
    rw [show 4=2+2 by decide,pow_add]
    have := (w.low (by decide : 33 ≤ 100000000)).trans (Nat.le_self_pow (by decide : 2≠0) _)
    exact Nat.mul_lt_mul_of_pos_right this (pow_pos w.yp _)
  linarith only [Nat.mul_le_mul_left C h₂,Nat.mul_le_mul_left (y^4) h₃,
    Nat.mul_le_mul_left (64*C) hv,Nat.mul_le_mul_left (256*C*(q*z^d)) hk,
    Nat.mul_le_mul_left (32*y*T.card) h₅,
    Nat.mul_lt_mul_of_pos_left h₆ (Nat.mul_pos w.qp h₄)]

theorem shade_cost {M : ℕ} (w : Scale q u y z) (hm : M ≤ z)
    (h : Stage q z d b G F J P) (hb : F.edgeSet.ncard ≤ M*q*G.edgeSet.ncard)
    {X : Finset W} (hx : 16*(q*z^d)*X.card ≤ G.edgeSet.ncard) (l : G.Copy F) :
    8*(picture l ∩ shade F P X).card ≤ G.edgeSet.ncard := by
  let D := q*z^d
  let L := q^2*z^(d+2)
  let A := sel univ (fun i => l i ∈ X ∧ val G i ≤ D)
  let B := sel univ (fun i => L < val F (l i) ∧ val G i ≤ D)
  let T (i : V) := (G.neighborFinset i).image (fun j => (l i,l j))
  let U (i : V) := (G.neighborFinset i).image (fun j => (l j,l i))
  have hh : picture l ∩ shade F P X ⊆ A.biUnion T ∪ B.biUnion U := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h₁
    have ha := mem_arcs.mp hij
    by_cases hi : val G i ≤ D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_sel.mpr ⟨mem_univ _,(mem_sel.mp h₂).2.1,hi⟩,
        mem_image.mpr ⟨j,(mem_neighborFinset _ _ _).mpr ha,rfl⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_sel.mpr ⟨mem_univ _,
      h.major i (l j) (lt_of_not_ge hi) (mem_sel.mp h₂).2.2,(h.side ha).resolve_left hi⟩,
      mem_image.mpr ⟨i,(mem_neighborFinset _ _ _).mpr ha.symm,rfl⟩⟩)
  have hA : (A.biUnion T).card ≤ X.card*D := by
    have h' : A.image (⇑l) ⊆ X := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_sel.mp hj).2.1
    have h'' := card_le_card h'
    rw [card_image_of_injective _ (show Function.Injective (⇑l) from l.injective)] at h''
    refine (dict_bound _ _ _ ?_).trans (Nat.mul_le_mul_right D h'')
    intro i hi
    refine card_image_le.trans ?_
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact (mem_sel.mp hi).2.2
  have hB : (B.biUnion U).card ≤ B.card*D := by
    refine dict_bound _ _ _ ?_
    intro i hi
    refine card_image_le.trans ?_
    rw [card_neighborFinset_eq_degree,←val_eq]
    exact (mem_sel.mp hi).2.2
  have hv : L*B.card ≤ 2*F.edgeSet.ncard := by
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (expensive F l l.injective L)
    exact fun i hi => mem_sel.mpr ⟨mem_univ _,(mem_sel.mp hi).2.1⟩
  have hz := w.big
  have hz' : 0 < z := by omega
  have hp := w.qp
  have hd : 32*D*(M*q) ≤ L := by
    have h' := Nat.mul_le_mul (show 32 ≤ z by omega) hm
    unfold D L
    rw [pow_add]
    linarith only [Nat.mul_le_mul_left (q^2*z^d) h']
  have hs : 16*D*B.card ≤ G.edgeSet.ncard := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < L by unfold L; positivity)
    linarith only [Nat.mul_le_mul_left (16*D) hv,Nat.mul_le_mul_left (32*D) hb,
      Nat.mul_le_mul_right G.edgeSet.ncard hd]
  change 16*D*X.card ≤ G.edgeSet.ncard at hx
  linarith only [(card_le_card hh).trans (card_union_le _ _),hA,hB,hx,hs]

end Stage

section Wall

structure Parade {I : Type} [Fintype I] (q u y z b d k e : ℕ) (R : SimpleGraph W)
    [Fintype W] (Y : I → Finset V) (L : I → V → Finset W) : Prop where
  wide : b ≤ 5000000
  slim : d ≤ 8000
  floor : q/y^32 ≤ k
  money : q ≤ z*e
  max : ∀ x, val R x ≤ q^256
  mass : R.edgeSet.ncard ≤ z*q*e
  sparse : ∀ U : Finset W, U.card ≤ u^2 → (part R U).card ≤ y^90*U.card
  count : q^32 * Fintype.card I ≤ 2^(k/u^6)*e
  width : ∀ i, (Y i).card ≤ k ∧ k ≤ y*(Y i).card
  short : ∀ i, ∀ j ∈ Y i, (L i j).card ≤ y^92
  low : ∀ i, ∀ j ∈ Y i, ∀ x ∈ L i j, val R x ≤ q^2*z^(d+2)
  robust : ∀ i, ∀ j ∈ Y i, robust R (y^3) (q^2/z^(b+3)) (L i j)
  matchable : ∀ i, ∃ f : V → W, Function.Injective f ∧ ∀ j ∈ Y i, f j ∈ L i j

def Wall (q u y z : ℕ) :=
  ∀ {I V W : Type} [Fintype I] [Fintype W] {b d k e : ℕ} {R : SimpleGraph W}
    {Y : I → Finset V} {L : I → V → Finset W}, Parade q u y z b d k e R Y L →
    ∃ X : Finset W, 16*(q*z^d)*X.card ≤ e ∧ ∀ i, ∃ T ⊆ Y i,
      (Y i).card ≤ y*T.card ∧ ∀ j ∈ T, L i j ⊆ X

variable [Fintype W] {G : SimpleGraph V} {J R F : SimpleGraph W} {P : W → Prop}
  {E : Finset (V × V)} {K : Finset (Finset (W × W))} {S : Finset V} {q u y z C M D b d : ℕ}

def reliable (G : SimpleGraph V) (F J R : SimpleGraph W) (P : W → Prop)
    (q y z b a : ℕ) (S : Finset V) (l : G.Copy F) (U : Finset V) (g : V → W) :=
  U ⊆ S ∧ (∀ j ∈ U, g j = l j) ∧ sends G J S l ∧
  rich J R (y^3) (q/z^b*(a/64)) (a/64) (S.image (⇑l)) (relabel (part G S) (⇑l)) ∧
  (∀ i ∈ S, checks G R P (q/y^32) (y^4) (⇑l) U i) ∧
  q/y^32*(∑ i ∈ S, (runoff G R (⇑l) i ∩ U).card) ≤ 4*(4*(a/y^8))

theorem arrives [Nonempty V] (w : Scale q u y z) (hc : C ≤ z) (hm : M ≤ z)
    (hd : D ≤ y^18) (h : Ticket q C M (u^2) D E G F) (st : Stage q z d b G F J P)
    (hs : S ∈ chunks E) (r : Bins J R K D (y^72) (u^2)) (bar : Wall q u y z) :
    ∃ X : Finset W, 16*(q*z^d)*X.card ≤ G.edgeSet.ncard ∧
    ∀ l : G.Copy F, sends G J S l →
      (relabel (part G S) (⇑l) \ arcs R).card ≤ 4*((insidePairs E S).card/y^8) →
      frame E S (⇑l) ∉ flagSet J R (y^3) (q/z^b) (insidePairs E S).card (S.image (⇑l)) →
      ∃ j ∈ picture l, j ∈ shade F P X := by
  let a := (insidePairs E S).card
  have hy := w.yp
  have hu := w.up
  have hz := w.big
  have hq := w.qp
  have cy := hc.trans w.zy
  have cn : C*(q/y^32) ≤ q := (Nat.mul_le_mul_right _ (cy.trans
    (Nat.le_self_pow (by decide : 32≠0) _))).trans (Nat.mul_div_le _ _)
  have cap : C*(y^4*(4*(q/y^32)*trials q)) ≤ q := by
    unfold trials
    refine (Nat.mul_le_mul cy (Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (w.low (by decide))) (Nat.mul_le_mul (w.low (by decide)) w.ymax)))).trans ?_
    rw [show y*(y^4*(y*(q/y^32)*(y*y^17)))=y^24*(q/y^32) by ring]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy (by decide))).trans (Nat.mul_div_le _ _)
  have hh : 8192*u^6*lg q ≤ q/y^32 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hy _)).mpr
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (w.low (by decide)))
      w.ymax)).trans ?_
    rw [show y*u^6*y^17*y^32 = y^50*u^6 by ring]
    exact (Nat.mul_le_mul_right _ (w.yu (by decide))).trans (by rw [←pow_succ']; exact w.uq (by decide))
  have hs' := (span_profile hs).1
  have h₁ := chunk_volume h.orient h.low hs
  have ha : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos hq hs').trans_le h₁)
  have hmin (i) (hi : i ∈ S) := h.low i (mem_active.mp
    (show i ∈ active G by rw [←h.orient.ends_eq]; exact (mem_chunks.mp hs).2.1 hi))
  have hS (i) (hi : i ∈ S) (j) (e : G.Adj i j) := (mem_chunks.mp hs).2.2 i hi j (h.orient.1.mpr e)
  have hv : a ≤ (part G S).card := card_le_card
    (by rw [←both_inside h.orient]; exact subset_union_left)
  have hj : ∀ x, val R x ≤ q^256 := fun _ => (val_mono (r.sub.trans st.sub) _).trans (cheap_max _ _ _)
  have hf := (r.sub.trans st.sub).trans (interior_le _ _)
  have hd₀ : 2 ≤ y^4 := (w.low (by decide)).trans (Nat.le_self_pow (by decide) _)
  have hj' : S.card ≤ 4*(a/y^8) := by
    have h₂ : y^8*(2*C) ≤ q := by
      refine (Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul (w.low (by decide)) cy)).trans ?_
      rw [←sq,←pow_add]
      exact w.yq (by decide)
    have h₃ : S.card ≤ a/y^8 := (Nat.le_div_iff_mul_le (pow_pos hy _)).mpr
      (Nat.le_of_mul_le_mul_left (by linarith only [Nat.mul_le_mul_right S.card h₂, show q*S.card ≤ 2*C*a from h₁])
        (Nat.mul_pos (by decide : 0 < 2) h.cpos))
    omega
  obtain ⟨A,hA,cover⟩ := seed_codes F h.orient hs (D := q^256) w.rate_pos
  let B := sel A (fun p => ∃ l : G.Copy F, reliable G F J R P q y z b a S l p.1 p.2)
  let L (i : B) := room G F R q z d y i.val.1 i.val.2
  choose f h₀ using (fun i : B => (mem_sel.mp i.property).2)
  have hs₀ := h₀
  unfold reliable at hs₀
  choose Y hY hY' good using fun i : B => roles w hc st hs' h₁ (sum_chunk h.orient hs) hv
    (fun j hj => Nat.pos_of_mul_pos_left (hq.trans_le (hmin j hj))) hS r.sub
    (show Function.Injective (⇑(f i)) from (f i).injective) (hs₀ i).2.2.1 (hs₀ i).2.2.2.1
    (hs₀ i).1 (hs₀ i).2.1 (hs₀ i).2.2.2.2.1 (hs₀ i).2.2.2.2.2

  have hsp (T : Finset W) (ht : T.card ≤ u^2) : (part R T).card ≤ y^90*T.card :=
    (r.sparse T ht).trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hd).trans
      (by rw [←pow_add])))
  have hP : Parade q u y z b d S.card G.edgeSet.ncard R Y L := by
    refine ⟨st.width,st.small,h.order hs cn,?_,hj,?_,hsp,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨i,hi⟩ := card_pos.mp hs'
      exact (hmin i hi).trans (Nat.mul_le_mul hc (val_le _ _))
    · exact (Set.ncard_le_ncard (edgeSet_mono hf)).trans (h.budget.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)))
    · rw [Fintype.card_coe]
      exact (Nat.mul_le_mul_left _ ((card_le_card (show B ⊆ A from
        fun _ hi => (mem_sel.mp hi).1)).trans hA)).trans
        (seed_rate h.large (pow_pos hu _) hh (Nat.div_le_self _ _) (h.order hs cn) h.fees)
    · intro i
      refine ⟨card_le_card (hY i),Nat.le_of_mul_le_mul_left ?_ hq⟩
      linarith only [h₁,Nat.mul_le_mul_left (2*C) (hY' i),
        Nat.mul_le_mul_right (Y i).card (thin_charge w hc st.small)]
    · intro i j hj'
      have h₃ : 16*y^90 ≤ u^2 :=
        (Nat.mul_le_mul_right _ (w.low (by decide))).trans (by
          rw [←pow_succ']; exact (w.yu (by decide)).trans (Nat.le_self_pow (by decide) _))
      have h₄ : C*(8*y^90) ≤ q :=
        (Nat.mul_le_mul cy (Nat.mul_le_mul_right _ (w.low (by decide)))).trans (by
          rw [←pow_succ',←pow_succ']; exact w.yq (by decide))
      refine ((checks.short (B:=fun x => val F x ≤ q^2*z^(d+2))
        ((hs₀ i).2.2.2.2.1 j (hY i hj')) (hs₀ i).2.1 hd₀ h₃
        (pow_pos hy _) (h.floor hs h₄ _ (hY i hj')) (f i).injective hsp).le).trans ?_
      refine (Nat.mul_le_mul_right _ (w.low (by decide))).trans ?_
      rw [←pow_succ']
      exact Nat.pow_le_pow_right hy (by decide)
    · exact fun _ _ _ _ hx => (val_mono hf _).trans ((hit_mem (P:=fun x => val F x ≤ q^2*z^(d+2))).mp (mem_sel.mp hx).1)
    · exact fun i j hj => (good i j hj).2.2
    exact fun i => ⟨f i,(f i).injective,fun j hj => (good i j hj).2.1⟩
  obtain ⟨X,hx,hT⟩ := bar hP
  refine ⟨X,hx,?_⟩
  intro l hl hbad hframe
  obtain ⟨U,hU,hk,hr,hc'⟩ := find_net ((show 2 ≤ 64 by decide).trans h.large) w.rate_pos (Nat.div_le_self _ _)
    (by omega : 1 ≤ y^4) hs' hj' h.vals hj (h.floor hs cap) hS hl.1 hbad P
  obtain ⟨g,hg,hg'⟩ := cover l (hl.mono st.sub) U hU hk
  have hrich : rich J R (y^3) (q/z^b*(a/64)) (a/64) (S.image (⇑l)) (relabel (part G S) (⇑l)) := by
    rw [←frame_both h.orient]
    exact by_contradiction (fun hn => hframe (hit_mem.mpr ⟨(frame_sub h.orient S (⇑l)).trans hl.sub,
      frame_card (E:=E) hl.1,hn⟩))
  let i : B := ⟨(U,g),mem_sel.mpr ⟨hg,l,hU.1,hg',hl,hrich,hr,hc'⟩⟩
  obtain ⟨T,ht,hk',ht'⟩ := hT i
  exact spent w hc st ha hmin (hY i) (hY' i) (fun j hj => (good i j hj).1)
    ht hk' hU.1 l hl hg' hc' ht'

theorem barricade [Nonempty V] (w : Scale q u y z) (hc : C ≤ z) (hm : M ≤ z)
    (hd : 0 < D) (hD : D ≤ y^18) (h : Ticket q C M (u^2) D E G F)
    (st : Stage q z d b G F J P) (bar : Wall q u y z) : False := by
  have hz := w.big
  have hy := w.yp
  have hzp : 0 < z := by omega
  have hq := w.qp
  have hl : 8*C*(q^2*z^(d+2)) ≤ q*(q*z^(d+4)) := by
    have h' := Nat.mul_le_mul (show 8 ≤ z by omega) hc
    rw [show d+4=d+2+2 by omega, pow_add z (d+2)]
    linarith only [Nat.mul_le_mul_left (q^2*z^(d+2)) h']
  have hu : q ≤ q*z^(d+4) := Nat.le_mul_of_pos_right _ (by positivity)
  have hv : q*z^(d+4) ≤ q*y^50 := Nat.mul_le_mul_left _
    ((w.towers (by have := st.small; omega)).trans (Nat.le_self_pow (by decide) _))
  have hn : q ≤ y^21*(q/z^4) :=
    (coarse_div (pow_pos hzp 4) ((w.towers (by decide)).trans w.yq')).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul (w.low (by decide)) (w.towers (by decide))).trans
        (by rw [←sq]; exact Nat.pow_le_pow_right hy (by decide))))
  have hb : 128 ≤ y^18 := (w.low (by decide)).trans (Nat.le_self_pow (by decide) _)
  have pr := w.prices hc hb hu hv hl (Nat.div_le_self _ (z^4)) hn
  obtain ⟨R,K,r⟩ := decompose J D (y^72) (u^2)
  have he : 4*128*J.edgeSet.ncard ≤ q/y^32*y^72*G.edgeSet.ncard := by
    have hF := st.sub.trans (interior_le _ _)
    refine (Nat.mul_le_mul_left _ ((Set.ncard_le_ncard (edgeSet_mono hF)).trans h.budget)).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (w.floor_cost hm hb)
  have hJ : ∀ i, val J i ≤ q^256 := fun i => (val_mono st.sub i).trans (cheap_max _ _ _)
  obtain ⟨S,hs,B,hcost,hf⟩ := focus pr h.orient h.low h.sparse (diversity w hc hm hd hD h)
    h.fees st.light st.sub he r (flagSet J R (y^3) (q/z^b))
    (fun _ _ hu hv => flag_price w hc st.light hl hJ st.large (st.width.trans (by decide)) R hu hv)
  obtain ⟨X,hx,hT⟩ := arrives w hc hm hD h st hs r bar
  obtain ⟨A,hA,ha⟩ := st.prune
  refine no_budget h.hosts (C := A ∪ (B ∪ shade F P X)) ?_ ?_
  · intro l
    by_contra hn
    have hl := ha l (fun ⟨i,hi,he⟩ => hn ⟨i,hi,mem_union_left _ he⟩) S
    have hh := hf l hl.1 (by
      rintro ⟨i,hi,he⟩
      rcases mem_union.mp he with h₁|h₂
      · exact hl.2 ⟨i,hi,h₁⟩
      exact hn ⟨i,hi,mem_union_right _ (mem_union_left _ h₂)⟩)
    obtain ⟨i,hi,hj⟩ := hT l hl.1 hh.1 hh.2
    exact hn ⟨i,hi,mem_union_right _ (mem_union_right _ hj)⟩
  intro l
  have hp : 0 < G.edgeSet.ncard := by
    obtain ⟨i,hi⟩ := card_pos.mp (span_profile hs).1
    exact (Nat.pos_of_mul_pos_left (hq.trans_le (h.low i
      (mem_active.mp (by rw [←h.orient.ends_eq]; exact (mem_chunks.mp hs).2.1 hi))))).trans_le
        (val_le _ _)
  linarith only [hp,capacity_add (picture l) A (B ∪ shade F P X),
    capacity_add (picture l) B (shade F P X), hA l,hcost l,shade_cost w hm st h.budget hx l]

end Wall

/- A mark is an ordered tuple of centres. Its tile contains their common
neighbours in the chosen degree range. Robust lists admit many useful marks,
while sparse neighbourhoods bound how many matched lists one tile can touch. -/
section Tiles
variable {X I : Type} {R : SimpleGraph V}

def word (S : Finset X) (l : ℕ) : Finset (Fin l → X) :=
  univ.image (fun f : Fin l → S => fun i => (f i).val)

theorem word_mem {S : Finset X} {l : ℕ} {v : Fin l → X} :
    v ∈ word S l ↔ ∀ i, v i ∈ S := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact fun i => (f i).property
  exact fun h => mem_image.mpr ⟨(fun i => ⟨v i,h i⟩),mem_univ _,rfl⟩

theorem num_words (S : Finset X) (l : ℕ) :
    (word S l).card = S.card^l := by
  unfold word
  rw [card_image_of_injective _ (fun _ _ h => funext (fun i => Subtype.ext (congrFun h i)))]
  simp

theorem flip_sum (A : Finset X) (B : Finset I) (f : X → Finset I) (g : I → Finset X)
    (h : ∀ x i, x ∈ A ∧ i ∈ f x ↔ i ∈ B ∧ x ∈ g i) :
    ∑ x ∈ A, (f x).card = ∑ i ∈ B, (g i).card := by
  have hf : ∀ x ∈ A, (f x).card = ∑ i ∈ B, if i ∈ f x then 1 else 0 := by
    intro x hx
    have hh : B.filter (· ∈ f x) = f x := Finset.ext (fun i =>
      mem_filter.trans ⟨And.right,fun hi => ⟨((h x i).mp ⟨hx,hi⟩).1,hi⟩⟩)
    rw [←Finset.card_filter,hh]
  have hg : ∀ i ∈ B, (g i).card = ∑ x ∈ A, if x ∈ g i then 1 else 0 := by
    intro i hi
    have hh : A.filter (· ∈ g i) = g i := Finset.ext (fun x =>
      mem_filter.trans ⟨And.right,fun hx => ⟨((h x i).mpr ⟨hi,hx⟩).1,hx⟩⟩)
    rw [←Finset.card_filter,hh]
  rw [sum_congr rfl hf,sum_comm,sum_congr rfl hg]
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun x hx => ?_))
  exact if_congr (by simpa only [hx,hi,true_and] using (h x i)) rfl rfl

theorem powers_near {T t : ℕ} {S : Finset V} (hr : robust R t T S) (ht : 0 < t) :
    T*S.card^t ≤ ∑ v, (near R S v).card^t := by
  let U (f : Fin t → V) := centres R (univ.image f)
  have hh := flip_sum (word S t) univ U (fun v => word (near R S v) t) (by
    intro f v
    simp only [U,word_mem,centre_mem,forall_mem_image,mem_univ,true_implies,true_and,
      near,mem_sel,adj_comm (G:=R) v,forall_and])
  simp only [num_words] at hh
  rw [←hh]
  have h' (f) (hf : f ∈ word S t) : T ≤ (U f).card := by
    have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
    exact hr _ (image_subset_iff.mpr (fun i _ => word_mem.mp hf i))
      (univ_nonempty.image _) (card_image_le.trans (by simp))
  refine le_trans ?_ (sum_le_sum h')
  rw [sum_const,smul_eq_mul,num_words,mul_comm]

theorem small_power {n m k r : ℕ} (hn : 0 < n) (h : n*(k-m) > k) :
    2^r*m^(n*r) ≤ k^(n*r) := by
  have h' : n*m ≤ (n-1)*k := by
    have : m ≤ k := by by_contra! h'; rw [Nat.sub_eq_zero_of_le h'.le,mul_zero] at h; omega
    rw [Nat.mul_sub_left_distrib] at h
    rw [Nat.sub_mul,one_mul]
    omega
  rw [pow_mul,pow_mul,←mul_pow]
  apply Nat.pow_le_pow_left
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn n)
  have h₁ := Nat.pow_le_pow_left h' n
  rw [mul_pow,mul_pow] at h₁
  linarith only [h₁,Nat.mul_le_mul_right (k^n) (bin_half hn)]

def lively (R : SimpleGraph V) (S : Finset V) (y : ℕ) :=
  hits (fun v => y^2*(S.card - (near R S v).card) ≤ S.card)

theorem sight {T y L : ℕ} {S : Finset V} (hr : robust R (y^3) T S)
    (hL' : 0 < L) (hs : S.Nonempty) (hl : ∀ x ∈ S, val R x ≤ L) (hy : 2 ≤ y) (hL : 2*L ≤ T*2^(y-1)) :
    ∃ x ∈ S, T ≤ 2*(near R (lively R S y) x).card := by
  let P := lively R S y
  let t := y^3-1
  let r := y^2*(y-1)
  have hy' : 0 < y := by omega
  have ht : r ≤ t := by
    unfold r t
    rw [pow_succ y 2,Nat.mul_sub_left_distrib,mul_one]
    have := pow_pos hy' 2
    omega
  have ht' : y^3 = t+1 := (Nat.sub_add_cancel (pow_pos hy' 3)).symm
  have hk := card_pos.mpr hs
  have hl' : ∑ v, (near R S v).card ≤ S.card*L := by
    rw [near_sum]
    refine (sum_le_sum (fun i hi => (near_val R univ i).trans (hl i hi))).trans ?_
    rw [sum_const,smul_eq_mul]
  have h₁ (v : V) :
      2*L*(near R S v).card^t ≤ T*S.card^t + (if v ∈ P then 2*L*S.card^t else 0) := by
    have hm : (near R S v).card ≤ S.card := card_le_card (fun _ h => (mem_sel.mp h).1)
    split
    · exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm t))
    rename_i h
    have h₀ := small_power (r:=y-1) (pow_pos hy' 2)
      (show y^2*(S.card-(near R S v).card) > S.card from lt_of_not_ge
        (fun hv => h (hit_mem.mpr hv)))
    have he : t = r+(t-r) := (Nat.add_sub_of_le ht).symm
    rw [add_zero,he,pow_add,pow_add]
    refine Nat.mul_le_mul_right _ hL |>.trans ?_
    rw [mul_assoc T, ←mul_assoc (2^_)]
    exact Nat.mul_le_mul_left T (Nat.mul_le_mul h₀ (Nat.pow_le_pow_left hm _))
  have h₂ := sum_le_sum (s:=univ) (fun v _ => Nat.mul_le_mul_right (near R S v).card (h₁ v))
  simp only [add_mul, mul_assoc, ←pow_succ, ite_mul, zero_mul, sum_add_distrib, ←mul_sum,
    ←sum_filter, filter_mem_eq_inter, univ_inter] at h₂
  have h₃ := powers_near hr (pow_pos hy' _)
  rw [ht'] at h₃
  have h₄ : T*S.card ≤ 2 * ∑ v ∈ P, (near R S v).card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hL' (pow_pos hk t))
    rw [pow_succ S.card] at h₃
    linarith only [h₂, Nat.mul_le_mul_left (2*L) h₃, Nat.mul_le_mul_left (T*S.card^t) hl']
  rw [near_sum,Finset.mul_sum] at h₄
  by_contra! hn
  have hv := sum_lt_sum_of_nonempty hs hn
  rw [sum_const,smul_eq_mul,mul_comm] at hv
  exact not_lt.mpr h₄ hv

def zone (R : SimpleGraph V) (T L : ℕ) :=
  hits (fun x => T ≤ val R x ∧ val R x ≤ L)

def friend (R : SimpleGraph V) (n : ℕ) (x : V) :=
  hits (fun v => n ≤ (near R (R.neighborFinset x) v).card)

def tile (R : SimpleGraph V) (T L : ℕ) {l : ℕ} (p : Fin l → V) :=
  sel (zone R T L) (fun v => ∀ i, R.Adj v (p i))

def marks (R : SimpleGraph V) (T L s l : ℕ) :=
  hits (fun p : Fin l → V => (tile R T L p).card ≤ s)

def breach (Y X : Finset V) (y : ℕ) := y*(Y \ X).card ≤ Y.card

theorem tile_cost {L T s l : ℕ} :
    T*∑ p ∈ marks R T L s l, (tile R T L p).card ≤ 2*R.edgeSet.ncard*L^l := by
  have h := flip_sum univ (zone R T L) (fun p : Fin l → V => tile R T L p)
    (fun x => word (R.neighborFinset x) l) (by
      intro p x; simp [tile,mem_sel,word_mem])
  have ht := sum_le_sum (fun i (hi : i ∈ zone R T L) =>
    show T ≤ val R i from (hit_mem.mp hi).1)
  rw [sum_const,smul_eq_mul] at ht
  have hv := ht.trans (val_total_le R _)
  simp only [num_words,card_neighborFinset_eq_degree,←val_eq] at h
  refine (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))).trans ?_
  rw [h]
  refine (Nat.mul_le_mul_left _ (sum_le_sum (fun i hi =>
    Nat.pow_le_pow_left (show val R i ≤ L from (hit_mem.mp hi).2) l))).trans ?_
  rw [sum_const,smul_eq_mul,←mul_assoc,mul_comm T]
  exact Nat.mul_le_mul_right _ hv

theorem breach_of_good {l T L y : ℕ} {S : Finset V} (h : S ⊆ zone R T L) (hy : 0 < y)
    (hl : l ≤ y) {p : Fin l → V} (hp : ∀ i, p i ∈ lively R S y) :
    breach S (tile R T L p) y := by
  have hh : S \ tile R T L p ⊆ univ.biUnion (fun i => S \ near R S (p i)) := by
    intro v hv
    obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp hv
    by_contra hn
    refine he (mem_sel.mpr ⟨h hs,fun i => ?_⟩)
    by_contra h'
    exact hn (mem_biUnion.mpr ⟨i,mem_univ _,Finset.mem_sdiff.mpr
      ⟨hs,fun h => h' (mem_sel.mp h).2.symm⟩⟩)
  have hv (i) (_ : i ∈ (univ : Finset (Fin l))) :
      y^2*(S \ near R S (p i)).card ≤ S.card := by
    rw [card_sdiff_of_subset (by exact fun _ hv => (mem_sel.mp hv).1)]
    have hh := hit_mem.mp (hp i)
    exact hh
  unfold breach
  apply Nat.le_of_mul_le_mul_left _ hy
  rw [←mul_assoc,←sq]
  refine (Nat.mul_le_mul_left _ ((card_le_card hh).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ hl

theorem tile_reach {S : Finset V} {T L s n y l : ℕ}
    (hr : robust R (y^3) T S) (hs : S.Nonempty) (hz : S ⊆ zone R T L)
    (hL' : 0 < L) (hy : 2 ≤ y) (hL : 2*L ≤ T*2^(y-1)) (hl : l ≤ y) (hl' : 0 < l)
    (hf : ∀ x ∈ zone R T L, (friend R n x).card ≤ s)
    (hc : ∀ x, (hops R x).card*n^l ≤ (T/4)^l) :
    (T/4)^l ≤ (sel (marks R T L s l) (fun p => breach S (tile R T L p) y)).card := by
  obtain ⟨x,hx,hp⟩ := sight hr hL' hs (fun _ hi => (hit_mem.mp (hz hi)).2) hy hL
  let P := near R (lively R S y) x
  let W := sel (marks R T L s l) (fun p => breach S (tile R T L p) y)
  let Q := hops R x \ friend R n x
  let B (v : V) := word (near R (R.neighborFinset x) v) l
  have hh : word P l ⊆ W ∪ Q.biUnion B := by
    intro p h
    have hp' (i) := mem_sel.mp (word_mem.mp h i)
    by_cases ht : (tile R T L p).card ≤ s
    · exact mem_union_left _ (mem_sel.mpr ⟨hit_mem.mpr ht,breach_of_good hz (by omega) hl
        (fun i => (hp' i).1)⟩)
    have hn : ¬ tile R T L p ⊆ friend R n x :=
      fun hc => ht ((card_le_card hc).trans (hf x (hz hx)))
    obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hn
    have h₀ := (mem_sel.mp hv).2
    let i : Fin l := ⟨0,hl'⟩
    have hv₁ : v ∈ hops R x := mem_biUnion.mpr ⟨x,mem_insert_self _ _,
      mem_biUnion.mpr ⟨p i,mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr (hp' i).2),
        mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr (h₀ i).symm)⟩⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv₁,hv'⟩,word_mem.mpr
      (fun j => mem_sel.mpr ⟨(mem_neighborFinset _ _ _).mpr (hp' j).2,h₀ j⟩)⟩)
  have hB : (Q.biUnion B).card ≤ (T/4)^l := by
    refine (dict_bound _ _ (n^l) ?_).trans
      ((Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans (hc x))
    intro v hv
    unfold B
    rw [num_words]
    exact Nat.pow_le_pow_left (le_of_not_ge (fun he =>
      (Finset.mem_sdiff.mp hv).2 (hit_mem.mpr he))) _
  have h₁ := (card_le_card hh).trans (card_union_le _ _)
  rw [num_words] at h₁
  have h₂ : 2*(T/4)^l ≤ P.card^l := by
    have hp₀ : 2*(T/4) ≤ P.card := by unfold P; omega
    refine (Nat.mul_le_mul_right _ (Nat.le_self_pow (ne_of_gt hl') 2)).trans ?_
    rw [←mul_pow]
    exact Nat.pow_le_pow_left hp₀ _
  change (T/4)^l ≤ W.card
  omega

theorem tile_capacity {Y : Finset X} {L : X → Finset V} {T L₀ s n y l : ℕ}
    (hr : ∀ i ∈ Y, robust R (y^3) T (L i))
    {g : X → V} (hg : Function.Injective g) (hg' : ∀ i ∈ Y, g i ∈ L i)
    (hy : 2 ≤ y) (hn : n ≤ T)
    (hf : ∀ x ∈ zone R T L₀, (friend R n x).card ≤ s)
    {p : Fin l → V} (hp : p ∈ marks R T L₀ s l)
    {A : Finset X} (ha : A ⊆ Y) (h : ∀ i ∈ A, ∃ x ∈ L i, x ∈ tile R T L₀ p) :
    A.card ≤ s^2 := by
  let U := tile R T L₀ p
  have hs : U.card ≤ s := by have h' := hit_mem.mp hp; exact h'
  have hh : A.image g ⊆ U.biUnion (friend R n) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx,hx'⟩ := h i hi
    have hv₁ : {x,g i} ⊆ L i := insert_subset hx (singleton_subset_iff.mpr (hg' _ (ha hi)))
    have hv₂ : ({x,g i} : Finset V).card ≤ y^3 :=
      (card_insert_le _ _).trans (by rw [card_singleton]; exact hy.trans (Nat.le_self_pow (by decide) _))
    have h₁ := hr i (ha hi) _ hv₁ (insert_nonempty _ _) hv₂
    have h₂ : centres R {x,g i} ⊆ near R (R.neighborFinset x) (g i) := by
      intro j hj
      have h' := centre_mem.mp hj
      exact mem_sel.mpr ⟨(mem_neighborFinset _ _ _).mpr (h' _ (mem_insert_self _ _)),
        h' _ (mem_insert_of_mem (mem_singleton_self _))⟩
    exact mem_biUnion.mpr ⟨x,hx', hit_mem.mpr (hn.trans (h₁.trans (card_le_card h₂)))⟩
  rw [sq,←card_image_of_injective A hg]
  exact (card_le_card hh).trans ((dict_bound U (friend R n) s
    (fun x hx => hf x (mem_sel.mp hx).1)).trans (Nat.mul_le_mul_right _ hs))

end Tiles

section Brick
variable {q y u z b d k e : ℕ} {I : Type} [Fintype I]
  {R : SimpleGraph W} [Fintype W] {Y : I → Finset V} {L : I → V → Finset W}

structure Brick (u y z b d q : ℕ) (R : SimpleGraph W) [Fintype W] (T A : ℕ) : Prop where
  base : q ≤ T
  need : u ≤ A
  ratio : A ≤ T/4 * z^(b+d+6)
  close : A/u ≤ T
  sight : 2*A ≤ T*2^(y-1)
  few : ∀ x ∈ zone R T A, (friend R (A/u) x).card ≤ u^2
  shadow : ∀ x, (hops R x).card*(A/u)^16384 ≤ (T/4)^16384

omit [Fintype V] in
theorem brick_estimate (w : Scale q u y z) (h : Parade q u y z b d k e R Y L) :
    Brick u y z b d q R (q^2/z^(b+3)) (q^2*z^(d+2)) := by
  let A := q^2*z^(d+2)
  let T := q^2/z^(b+3)
  let G := z^(b+d+6)
  have hz := w.big
  have hz' : 0 < z := by omega
  have hp := w.qp
  have hu := w.up
  have hy := w.ybig
  have hG : G ≤ y := w.towers (by have := h.wide; have := h.slim; omega)
  have ht : q ≤ T := (Nat.le_div_iff_mul_le (pow_pos hz' _)).mpr
    ((Nat.mul_le_mul_left _ ((w.towers (by have := h.wide; omega)).trans w.yq')).trans_eq
      (by rw [sq]))
  have ha : u ≤ A := w.uq'.trans ((Nat.le_self_pow (by decide : 2≠0) q).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hz' _)))
  have ht₁ : 4 ≤ T := (show 4 ≤ 64 by decide).trans (w.high.trans ht)
  have ht₂ := coarse_div (by decide : 0 < 4) ht₁
  have ht₃ := Nat.mul_div_le T 4
  have ht₄ : T*z^(b+3)*2 ≥ q^2 := by
    have h₀ : z^(b+3) ≤ q := (w.towers (by have := h.wide; omega)).trans w.yq'
    have h₁ := coarse_div (pow_pos hz' _) (h₀.trans (Nat.le_self_pow (by decide : 2≠0) _))
    exact h₁.trans_eq (by unfold T; ring)
  have h₁ : A ≤ T/4 * G := by
    have h₂ : 16*(z^(b+3)*z^(d+2)) ≤ G := by
      rw [←pow_add, show b+3+(d+2) = b+d+5 by omega]
      exact (Nat.mul_le_mul_right _ (show 16 ≤ z by omega)).trans_eq (pow_succ' _ _).symm
    unfold A
    linarith only [Nat.mul_le_mul_right (z^(d+2)) ht₄,
      Nat.mul_le_mul_right (2*z^(b+3)*z^(d+2)) ht₂,Nat.mul_le_mul_left (T/4) h₂]
  have h₂ : A ≤ T/4 * y := h₁.trans (Nat.mul_le_mul_left _ hG)
  have h₃ : A/u ≤ T := (Nat.div_le_of_le_mul (h₂.trans
    ((Nat.mul_le_mul (Nat.div_le_self _ _) w.yu').trans_eq (mul_comm _ _))))
  have h₄ : 2*A ≤ T*2^(y-1) := by
    have h₀ : y ≤ 2^(y-1) := by have := Nat.lt_two_pow_self (n:= y-1); omega
    exact (Nat.mul_le_mul_left _ h₂).trans (by rw [←mul_assoc]; exact Nat.mul_le_mul (by omega) h₀)
  refine ⟨ht,ha,h₁,h₃,h₄,?_,?_⟩
  · intro x hx
    obtain ⟨hv,hv'⟩ := hit_mem.mp hx
    change T ≤ val R x at hv
    change val R x ≤ A at hv'
    let r := u^2/2
    have hr : r ≤ u^2 := Nat.div_le_self _ _
    refine (sparse_near (Y:=R.neighborFinset x) (d:=A/u) h.sparse
      (Nat.mul_div_le _ 2) ?_ ?_ (fun i hi => by have h' := hit_mem.mp hi; exact h')).le.trans hr
    · rw [card_neighborFinset_eq_degree,←val_eq]
      exact hr.trans ((w.uq (by decide)).trans (ht.trans hv))
    rw [card_neighborFinset_eq_degree,←val_eq]
    have hu' : 16*y^90 ≤ u := (Nat.mul_le_mul_right _ (w.low (by decide))).trans
      (by rw [←pow_succ']; exact w.yu (by decide))
    have hr' : 4*y^90*u < r := by
      have h₀ : 3 ≤ u := (w.low (by decide)).trans w.yu'
      have h₁₀ : 4 ≤ u^2 := by nlinarith
      have h₁₁ : 16*y^90*u ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hu'
      rw [mul_assoc 16] at h₁₁
      rw [mul_assoc 4]
      unfold r
      omega
    refine (Nat.mul_le_mul_left _ hv').trans_lt ?_
    refine (Nat.mul_le_mul_left _ (coarse_div hu ha)).trans_lt ?_
    exact lt_of_eq_of_lt (by ring : 2*y^90*(2*u*(A/u)) = A/u*(4*y^90*u))
      (Nat.mul_lt_mul_of_pos_left hr' (Nat.div_pos ha hu))
  intro x
  have hx : (hops R x).card ≤ u^(15*1024) := by
    have hq₁ : q^256+1 ≤ q^257 := by
      rw [pow_succ q 256]
      have hh := Nat.mul_le_mul_left (q^256) (show 2 ≤ q from (by decide : 2≤64).trans w.high)
      have := pow_pos hp 256
      omega
    refine (hops_card h.max x).trans ((Nat.pow_le_pow_left
      (hq₁.trans (Nat.pow_le_pow_left w.umax _)) 3).trans ?_)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right hu (by decide)
  have hn : u^15*(A/u)^16 ≤ (T/4)^16 := by
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [←mul_assoc,←pow_succ',←mul_pow,mul_comm u (_^16)]
    exact (Nat.pow_le_pow_left ((Nat.mul_div_le A u).trans h₂) _).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (w.yu (by decide)))
  change _ * (A/u)^16384 ≤ (T/4)^16384
  refine (Nat.mul_le_mul_right _ hx).trans ?_
  have h₅ := Nat.pow_le_pow_left hn 1024
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at h₅
  exact h₅

def quota (z : ℕ) := z^90000000000

theorem quota_rate (w : Scale q u y z) :
    2 ≤ quota z ∧ quota z ^100 ≤ y := by
  have hz := w.big
  exact ⟨(show 2 ≤ z by omega).trans (Nat.le_self_pow (by decide) _),by
    unfold quota; rw [←pow_mul]; exact w.towers (by decide)⟩

omit [Fintype V] in
theorem tile_budget (w : Scale q u y z) (h : Parade q u y z b d k e R Y L)
    {T A : ℕ} (ht : T = q^2/z^(b+3)) (r : Brick u y z b d q R T A) :
    100000*(q*z^d)*(∑ p ∈ marks R T A (u^2) 16384, (tile R T A p).card) ≤
      (T/4)^16384*quota z*e := by
  have hz := w.big
  have hz' : 0 < z := by omega
  have hp := w.qp
  have hT := w.qp.trans_le r.base
  have hx : z^(b+3) ≤ q^2 := ((w.towers (by have := h.wide; omega)).trans w.yq').trans
    (Nat.le_self_pow (by decide) _)
  have hh : q^2 ≤ 2*z^(b+3)*T := by rw [ht]; exact coarse_div (pow_pos hz' _) hx
  let N := (b+d+6)*16384
  have h₁ : 100000*(q*z^d)*(2*(z*q))*z^N ≤ T*quota z := by
    have h₂ : 400000*z^d*z*z^(b+3)*z^N ≤ quota z := by
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (show 400000 ≤ z by omega))))).trans ?_
      rw [←pow_succ',←pow_succ,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right hz' (by unfold N; have := h.wide; have := h.slim; omega)
    linarith only [Nat.mul_le_mul_right T h₂,Nat.mul_le_mul_left (200000*z^d*z*z^N) hh]
  apply Nat.le_of_mul_le_mul_left _ hT
  rw [mul_left_comm T]
  refine (Nat.mul_le_mul_left _ ((tile_cost (R:=R)).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ h.mass) (Nat.pow_le_pow_left r.ratio 16384)))).trans ?_
  rw [mul_pow,←pow_mul]
  change 100000*(q*z^d)*(2*(z*q*e)*((T/4)^16384*z^N)) ≤ _
  linarith only [Nat.mul_le_mul_right ((T/4)^16384*e) h₁]
end Brick

/- Buy simultaneous progress by minimizing an exponential cost times a
regularized sum of row losses over finite vertex sets. Compare the minimizer
to its union with each mark, and sum. No independent-event hypothesis is needed. -/
section Potential

open Real
variable {X : Type} {M g n h a b : ℕ}

def loss (M g n h : ℕ) : ℝ :=
  if n ≤ g*h then 0 else Real.exp (-(4*(M:ℝ)*g*h/n))

theorem loss_range (M g n h : ℕ) : 0 ≤ loss M g n h ∧ loss M g n h ≤ 1 := by
  unfold loss
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))⟩

theorem low_loss (h' : g*h < n) : 1 ≤ Real.exp (4*(M:ℝ))*loss M g n h := by
  rw [loss,if_neg (not_le.mpr h'),←Real.exp_add]
  apply Real.one_le_exp_iff.mpr
  rw [←sub_eq_add_neg,sub_nonneg,div_le_iff₀ (by exact_mod_cast (Nat.zero_le _).trans_lt h' : (0:ℝ) < n)]
  rw [mul_assoc (4*(M:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h'.le) (by positivity)

theorem step_loss (hh : h+a ≤ b) (ha : 4*M*g*a ≤ n) :
    2*(M:ℝ)*g*a*loss M g n h ≤ (n:ℝ)*(loss M g n h - loss M g n b) := by
  by_cases ht : n ≤ g*h
  · rw [loss,if_pos ht,loss,if_pos (ht.trans (Nat.mul_le_mul_left g (by omega)))]
    simp
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r : ℝ := 4*(M:ℝ)*g*a/n
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast ha)
  have hp : Real.exp (-r) ≤ 1-r/2 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos r)
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne']
    exact (show 1 ≤ (1-r/2)*(r+1) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  have he : loss M g n b ≤ loss M g n h*Real.exp (-r) := by
    rw [loss,loss,if_neg ht]
    split
    · positivity
    rw [←Real.exp_add, Real.exp_le_exp,←neg_add,neg_le_neg_iff]
    unfold r
    rw [←add_div,←mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hh)
      (by positivity)) hn.le
  have hv := he.trans (mul_le_mul_of_nonneg_left hp (loss_range _ _ _ _).1)
  have hq : r*n = 4*(M:ℝ)*g*a := div_mul_cancel₀ _ hn.ne'
  linarith only [mul_le_mul_of_nonneg_left hv hn.le,congrArg (fun x => x*loss M g n h) hq]

variable {J : Type} {marks' : Finset J} {S : Finset X} {L : X → Finset V}
  {B : J → Finset V} {D w y : ℕ}

def got (S : Finset X) (L : X → Finset V) (y : ℕ) (U : Finset V) :=
  sel S (fun i => breach (L i) U y)

omit [Fintype V] in
theorem got_mono {U T : Finset V} (h : U ⊆ T) : got S L y U ⊆ got S L y T := by
  intro i hi
  obtain ⟨hx,he⟩ := mem_sel.mp hi
  refine mem_sel.mpr ⟨hx,(Nat.mul_le_mul_left _ (card_le_card ?_)).trans he⟩
  exact fun _ hj => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,fun hh =>
    (Finset.mem_sdiff.mp hj).2 (h hh)⟩

def dues (M g y : ℕ) (S : Finset X) (L : X → Finset V) (U : Finset V) :=
  loss M g S.card (got S L y U).card

omit [Fintype V] in
theorem collection (hg : 2 ≤ g) (hw : 4*M*g*w ≤ S.card)
    (hh : ∀ i ∈ S, D ≤ (sel marks' (fun p => breach (L i) (B p) y)).card)
    (hm : ∀ p ∈ marks', (got S L y (B p) \ got S L y ∅).card ≤ w)
    (U : Finset V) :
    D*(M:ℝ)*g * dues M g y S L U ≤
      ∑ p ∈ marks', (dues M g y S L U - dues M g y S L (U ∪ B p)) := by
  let A := got S L y U
  let H (p) := got S L y (B p) \ A
  have h₀ := flip_sum marks' (S \ A) H
    (fun i => sel marks' (fun p => breach (L i) (B p) y)) (by
      intro p i
      simp only [H,got,Finset.mem_sdiff,mem_sel]
      tauto)
  have h₁ : (S.card-A.card)*D ≤ ∑ p ∈ marks', (H p).card := by
    rw [h₀]
    refine le_trans ?_ (sum_le_sum (fun i hi => hh i (Finset.mem_sdiff.mp hi).1))
    rw [sum_const,smul_eq_mul, card_sdiff_of_subset (show A ⊆ S from fun _ hi => (mem_sel.mp hi).1)]
  have h₂ (p) (hp : p ∈ marks') : (H p).card ≤ w := by
    refine (card_le_card ?_).trans (hm p hp)
    exact fun _ hi => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,fun he =>
      (Finset.mem_sdiff.mp hi).2 (got_mono (empty_subset _) he)⟩
  have h₃ (p) (_ : p ∈ marks') : A.card + (H p).card ≤ (got S L y (U ∪ B p)).card := by
    have hd : Disjoint A (H p) :=
      Finset.disjoint_left.mpr (fun _ hi hh => (Finset.mem_sdiff.mp hh).2 hi)
    rw [←card_union_of_disjoint hd]
    exact card_le_card (union_subset (got_mono subset_union_left)
      (sdiff_subset.trans (got_mono subset_union_right)))
  by_cases ht : S.card ≤ g*A.card
  · have hu : dues M g y S L U = 0 := if_pos ht
    rw [hu,mul_zero]
    refine sum_nonneg (fun p hp => ?_)
    have hh' : S.card ≤ g*(got S L y (U ∪ B p)).card := ht.trans
      (Nat.mul_le_mul_left _ (card_le_card (got_mono subset_union_left)))
    rw [show dues M g y S L (U ∪ B p) = 0 from if_pos hh',sub_zero]
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have h₄ := sum_le_sum (fun p hp => step_loss (M:=M) (g:=g) (h₃ p hp)
    ((Nat.mul_le_mul_left _ (h₂ p hp)).trans hw))
  simp only [←sum_mul,←mul_sum] at h₄
  apply le_of_mul_le_mul_left _ hs
  refine le_trans ?_ h₄
  have h₅ : S.card*D ≤ 2*(∑ p ∈ marks', (H p).card) := by
    have := Nat.mul_le_mul_right A.card hg
    refine (Nat.mul_le_mul_right _ (by omega : S.card ≤ 2*(S.card-A.card))).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h₁
  have h₆ : S.card*(D:ℝ) ≤ 2*∑ p ∈ marks', ((H p).card:ℝ) := by exact_mod_cast h₅
  unfold dues
  change (S.card:ℝ)*(_*loss M g S.card A.card) ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₆ (mul_nonneg (show (0:ℝ) ≤ M*(g:ℝ) by positivity)
    (loss_range M g S.card A.card).1)]

theorem purchase {rate τ A : ℝ} {P : Finset V → ℝ} (hM : 1 ≤ M)
    (hP : ∀ U, 0 ≤ P U) (hi : P ∅ ≤ A) (hl : 0 < rate) (ht : 0 ≤ τ)
    (hc : 2*τ*(∑ p ∈ marks', ((B p).card:ℝ)) ≤ rate)
    (hg : ∀ U, rate * P U ≤ ∑ p ∈ marks', (P U - P (U ∪ B p))) :
    ∃ U : Finset V, τ*(U.card:ℝ) ≤ 9*M ∧ Real.exp (8*(M:ℝ))*P U ≤ A := by
  have ha := (hP _).trans hi
  let r := Real.exp (8*(M:ℝ))
  have hr : 0 < r := Real.exp_pos _
  by_cases h : A = 0
  · exact ⟨∅,by simp,by rw [show P ∅ = 0 from le_antisymm (hi.trans_eq h) (hP _),mul_zero]; exact ha⟩
  have ha' := lt_of_le_of_ne ha (Ne.symm h)
  let L (U : Finset V) := A + r*P U
  have hL (U) : A ≤ L U := le_add_of_nonneg_right (mul_nonneg hr.le (hP _))
  obtain ⟨U,_,hm⟩ := exists_min_image univ (fun U : Finset V => Real.exp (τ*U.card)*L U)
    univ_nonempty
  refine ⟨U,?_,?_⟩
  · apply Real.exp_le_exp.mp
    apply le_of_mul_le_mul_right _ ha'
    have h₁ := (mul_le_mul_of_nonneg_left (hL U) (Real.exp_pos _).le).trans (hm ∅ (mem_univ _))
    simp only [card_empty,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] at h₁
    refine h₁.trans ?_
    have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h₂ : 1 ≤ r := Real.one_le_exp_iff.mpr (by positivity)
    have h₃ : 2 ≤ Real.exp M := (show (2:ℝ) ≤ M+1 by linarith).trans (Real.add_one_le_exp _)
    rw [show 9*(M:ℝ)=8*M+M by ring,Real.exp_add]
    change A + r*P ∅ ≤ r*Real.exp M*A
    linarith only [mul_le_mul_of_nonneg_left hi hr.le,mul_le_mul_of_nonneg_right h₂ ha,
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg hr.le ha)]
  have h₁ (p) (_ : p ∈ marks') :
      r*(P U - P (U ∪ B p)) ≤ τ*(B p).card*L U := by
    have h₂ := ((hm _ (mem_univ (U ∪ B p))).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show ((U ∪ B p).card:ℝ) ≤ U.card + ((B p).card:ℝ) by exact_mod_cast card_union_le U (B p)) ht))
      (ha.trans (hL _))))
    rw [mul_add τ,Real.exp_add,mul_assoc (Real.exp _)] at h₂
    have h₃ := le_of_mul_le_mul_left h₂ (Real.exp_pos _)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (-(τ*(B p).card))).le
    rw [←mul_assoc, ←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h₄
    have h₅ := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
      (ha.trans (hL U))).trans h₄
    change _ ≤ _*L U
    unfold L at h₅ ⊢
    linarith only [h₅]
  have h₂ := sum_le_sum h₁
  rw [←mul_sum,←sum_mul,←mul_sum] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left (hg U) hr.le).trans h₂
  have h₄ := mul_le_mul_of_nonneg_right hc (ha.trans (hL U))
  unfold L at h₃ h₄
  apply le_of_mul_le_mul_left _ hl
  change rate*(r*P U) ≤ _
  linarith only [h₃,h₄]

theorem retail {I X : Type} {A : Finset I} {S : I → Finset X} {L : I → X → Finset V}
    {c e : ℕ} (hM : 1 ≤ M) (hg : 2 ≤ g) (hd : 0 < D) (he : 0 < e)
    (hw : ∀ i ∈ A, 4*M*g*w ≤ (S i).card)
    (hh : ∀ i ∈ A, ∀ j ∈ S i, D ≤ (sel marks' (fun p => breach (L i j) (B p) y)).card)
    (hm : ∀ i ∈ A, ∀ p ∈ marks', (got (S i) (L i) y (B p) \ got (S i) (L i) y ∅).card ≤ w)
    (hc : 100000*c*(∑ p ∈ marks', (B p).card) ≤ D*g*e) :
    ∃ U : Finset V, 4096*c*U.card ≤ e ∧ ∃ A' ⊆ A,
      2^(4*M)*(A \ A').card ≤ A.card ∧
      ∀ i ∈ A', (S i).card ≤ g*(got (S i) (L i) y U).card := by
  let P (U : Finset V) := ∑ i ∈ A, dues M g y (S i) (L i) U
  let τ := 50000*(M:ℝ)*c/e
  let rate := D*(M:ℝ)*g
  have hm' : 0 < M := hM
  have hp : 0 < g := by omega
  have h₁ (U) : 0 ≤ P U := sum_nonneg (fun i _ => (loss_range _ _ _ _).1)
  have h₂ : P ∅ ≤ (A.card:ℝ) := by
    refine (sum_le_sum (s:=A) (fun i _ =>
      show dues M g y (S i) (L i) ∅ ≤ 1 from (loss_range _ _ _ _).2)).trans ?_
    simp
  have h₃ : 2*τ*(∑ p ∈ marks', ((B p).card:ℝ)) ≤ rate := by
    have hh' : 100000*(c:ℝ)*(∑ p ∈ marks', ((B p).card:ℝ)) ≤ D*(g:ℝ)*e := by exact_mod_cast hc
    unfold τ rate
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℝ) M)]
  have h₄ (U) : rate*P U ≤ ∑ p ∈ marks', (P U - P (U ∪ B p)) := by
    unfold P
    simp only [mul_sum,←sum_sub_distrib]
    rw [sum_comm (s:=marks')]
    exact sum_le_sum (fun i hi => collection hg (hw i hi) (hh i hi) (hm i hi) U)
  obtain ⟨U,hu,hu'⟩ := purchase hM h₁ h₂ (by unfold rate; positivity) (by unfold τ; positivity) h₃ h₄
  let T := sel A (fun i => (S i).card ≤ g*(got (S i) (L i) y U).card)
  refine ⟨U,?_,T,fun _ h => (mem_sel.mp h).1,?_,fun _ h => (mem_sel.mp h).2⟩
  · unfold τ at hu
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    have h₀ : 4096*(c:ℝ)*U.card ≤ e := by
      apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
      linarith only [hu,show 0 ≤ (M:ℝ)*c*U.card by positivity]
    exact_mod_cast h₀
  have h₅ : ((A \ T).card:ℝ) ≤ Real.exp (4*(M:ℝ))*P U := by
    unfold P
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A \ T ⊆ A from sdiff_subset)
      (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (loss_range _ _ _ _).1))
    have h₀ (i) (hi : i ∈ A \ T) : 1 ≤ Real.exp (4*(M:ℝ))*dues M g y (S i) (L i) U :=
      low_loss (lt_of_not_ge (fun h =>
        (Finset.mem_sdiff.mp hi).2 (mem_sel.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)))
    exact le_trans (by simp) (sum_le_sum h₀)
  have h₆ : (2:ℝ)^(4*M) ≤ Real.exp (4*(M:ℝ)) := by
    have hh' : Real.exp (4*(M:ℝ)) = Real.exp 1 ^ (4*M) := by
      rw [←Real.exp_nat_mul]; norm_num
    rw [hh']
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  have h₇ := (mul_le_mul h₆ h₅ (by positivity) (Real.exp_pos _).le)
  rw [←mul_assoc,←Real.exp_add,show 4*(M:ℝ)+4*M=8*M by ring] at h₇
  exact_mod_cast h₇.trans hu'
end Potential

/- Repeat the purchase 93 times. The surviving rows have empty residual
lists since their original size was at most y^92. Pay for all failed rows directly. -/
section Drills
variable {q y u z b d k e : ℕ} {I : Type} [Fintype I]
  {R : SimpleGraph W} [Fintype W] {Y : I → Finset V} {L : I → V → Finset W}

omit [Fintype V] in
theorem up_budget (w : Scale q u y z) (h : Parade q u y z b d k e R Y L) :
    0 < k/u^6 ∧ y^2*(4*(k/u^6)*quota z*(u^2)^2) ≤ k := by
  have hu := w.up
  have hy := w.yp
  have h₁ : u^6 ≤ q/y^32 := (Nat.le_div_iff_mul_le (pow_pos hy _)).mpr
    ((Nat.mul_le_mul_left _ (w.yu (by decide))).trans (by rw [←pow_succ]; exact w.uq (by decide)))
  refine ⟨Nat.div_pos (h₁.trans h.floor) (pow_pos hu _),le_trans ?_ (Nat.mul_div_le k (u^6))⟩
  have h₂ := (Nat.le_self_pow (by decide : 100≠0) (quota z)).trans (quota_rate w).2
  have h₃ : y^2*4*quota z ≤ u^2 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (w.low (by decide))) h₂).trans ?_
    rw [←pow_succ, ←pow_succ]
    exact (w.yu (by decide)).trans (Nat.le_self_pow (by decide) _)
  linarith only [Nat.mul_le_mul_right ((k/u^6)*(u^2)^2) h₃]

omit [Fintype V] in
theorem one_drill (w : Scale q u y z) (h : Parade q u y z b d k e R Y L)
    (A : Finset I) (S : I → Finset V) (X : Finset W)
    (hs : ∀ i ∈ A, S i ⊆ Y i ∧ k ≤ y^2*(S i).card) :
    ∃ U : Finset W, 4096*(q*z^d)*U.card ≤ e ∧ ∃ A' ⊆ A, 2^(4*(k/u^6))*(A \ A').card ≤ A.card ∧
      ∃ S' : I → Finset V, ∀ i ∈ A', S' i ⊆ S i ∧ (S i).card ≤ quota z*(S' i).card ∧
        ∀ j ∈ S' i, y*(L i j \ (X ∪ U)).card ≤ (L i j \ X).card := by
  let T := q^2/z^(b+3)
  let K := q^2*z^(d+2)
  let W' (i : I) (j : V) := L i j \ X
  have r := brick_estimate w h
  have hh := tile_budget w h rfl r
  have sh := r.shadow
  generalize hl : 16384 = l at hh sh
  have hly : l ≤ y := hl ▸ (w.low (by decide : 16384 ≤ 100000000))
  have hlp : 0 < l := hl ▸ (by decide : 0 < 16384)
  let B := marks R T K (u^2) l
  have hy : 2 ≤ y := w.low (by decide)
  have hc : 0 < T/4 := Nat.div_pos (((by decide : 4 ≤ 64).trans w.high).trans r.base) (by decide)
  have ht := r.sight
  have he : 0 < e := Nat.pos_of_mul_pos_left (w.qp.trans_le h.money)
  have hw (i) (hi : i ∈ A) : 4*(k/u^6)*quota z*(u^2)^2 ≤ (S i).card :=
    Nat.le_of_mul_le_mul_left ((up_budget w h).2.trans (hs i hi).2) (pow_pos w.yp _)
  have h₁ (i) (hi : i ∈ A) (j) (hj : j ∈ S i) :
      (T/4)^l ≤ (sel B (fun p => breach (W' i j) (tile R T K p) y)).card := by
    have hj' := (hs i hi).1 hj
    have hr := h.robust i j hj'
    have hz : L i j ⊆ zone R T K := by
      intro x hx
      have h₀ := hr {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
        (by rw [card_singleton]; exact pow_pos w.yp _)
      have hx' : centres R {x} ⊆ R.neighborFinset x := fun a ha =>
        (mem_neighborFinset _ _ _).mpr (centre_mem.mp ha x (mem_singleton_self _))
      refine hit_mem.mpr ⟨?_,h.low i j hj' x hx⟩
      rw [val_eq,←card_neighborFinset_eq_degree]
      exact h₀.trans (card_le_card hx')
    by_cases hn : (W' i j).Nonempty
    · exact tile_reach (fun _ h' => hr _ (h'.trans sdiff_subset)) hn (sdiff_subset.trans hz)
        (w.up.trans_le r.need) hy ht hly hlp r.few sh
    obtain ⟨f,_,hf⟩ := h.matchable i
    rw [not_nonempty_iff_eq_empty.mp hn]
    refine le_trans (tile_reach hr ⟨_,hf j hj'⟩ hz (w.up.trans_le r.need) hy ht
      hly hlp r.few sh) (card_le_card ?_)
    exact fun _ h => mem_sel.mpr ⟨(mem_sel.mp h).1,by simp [breach]⟩

  have h₂ (i) (hi : i ∈ A) (p) (hp : p ∈ B) :
      (got (S i) (W' i) y (tile R T K p) \ got (S i) (W' i) y ∅).card ≤ (u^2)^2 := by
    obtain ⟨f,hf,hf'⟩ := h.matchable i
    refine tile_capacity (h.robust i) hf hf' hy r.close r.few hp
      (fun _ hj => (hs i hi).1 (mem_sel.mp (Finset.mem_sdiff.mp hj).1).1) ?_
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hs,h₃⟩ := mem_sel.mp hj
    by_contra! hn
    have h₄ : W' i j \ tile R T K p = W' i j := by
      exact sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr
        (fun x hx => hn x (Finset.mem_sdiff.mp hx).1))
    apply hj'
    refine mem_sel.mpr ⟨hs,?_⟩
    unfold breach at h₃ ⊢
    rw [h₄] at h₃
    rwa [sdiff_empty]
  obtain ⟨U,hu,A',ha,h₃,h₄⟩ := retail (up_budget w h).1 (quota_rate w).1 (pow_pos hc _) he
    hw h₁ h₂ hh
  refine ⟨U,hu,A',ha,h₃,fun i => got (S i) (W' i) y U,fun i hi =>
    ⟨(fun _ hj => (mem_sel.mp hj).1),h₄ i hi,?_⟩⟩
  intro j hj
  have h₅ := (mem_sel.mp hj).2
  have h₆ : L i j \ (X ∪ U) = W' i j \ U := by
    ext x
    simp only [W',Finset.mem_sdiff,mem_union,not_or,and_assoc]
  rw [h₆]
  exact h₅

omit [Fintype V] in
theorem drills (w : Scale q u y z) (h : Parade q u y z b d k e R Y L)
    (n : ℕ) (hn : n ≤ 100) :
    ∃ X : Finset W, 4096*(q*z^d)*X.card ≤ n*e ∧
    ∃ A : Finset I, 2^(4*(k/u^6))*(univ \ A).card ≤ n*Fintype.card I ∧
    ∃ S : I → Finset V, ∀ i ∈ A, S i ⊆ Y i ∧ (Y i).card ≤ (quota z)^n*(S i).card ∧
      ∀ j ∈ S i, y^n*(L i j \ X).card ≤ (L i j).card := by
  induction n with
  | zero =>
    refine ⟨∅,by simp,univ,by simp,Y,?_⟩
    simp
  | succ n ih =>
    obtain ⟨X,hx,A,ha,S,hs⟩ := ih (by omega)
    have h₁ : quota z ^ n ≤ y := (Nat.pow_le_pow_right
      (show 0 < quota z by have := (quota_rate w).1; omega) (by omega : n ≤ 100)).trans
      (quota_rate w).2
    have h₂ (i) (hi : i ∈ A) : S i ⊆ Y i ∧ k ≤ y^2*(S i).card := by
      refine ⟨(hs i hi).1,((h.width i).2.trans (Nat.mul_le_mul_left _ (hs i hi).2.1)).trans ?_⟩
      rw [sq,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)
    obtain ⟨U,hu,B,hb,hb',T,ht⟩ := one_drill w h A S X h₂
    refine ⟨X ∪ U,?_,B,?_,T,?_⟩
    · refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
      rw [mul_add,Nat.succ_mul n]
      exact Nat.add_le_add hx hu
    · have hi : (univ \ B : Finset I) ⊆ (univ \ A) ∪ (A \ B) := by
        intro i hi
        simp only [Finset.mem_sdiff,mem_union] at *
        tauto
      refine (Nat.mul_le_mul_left _ ((card_le_card hi).trans (card_union_le _ _))).trans ?_
      rw [mul_add,Nat.succ_mul n]
      exact Nat.add_le_add ha (hb'.trans (card_le_univ _))
    intro i hi
    obtain ⟨hs₁,hs₂,hs₃⟩ := hs i (hb hi)
    obtain ⟨ht₁,ht₂,ht₃⟩ := ht i hi
    refine ⟨ht₁.trans hs₁,?_,fun j hj => ?_⟩
    · rw [pow_succ,mul_assoc]
      exact hs₂.trans (Nat.mul_le_mul_left _ ht₂)
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (ht₃ j hj)).trans (hs₃ j (ht₁ hj))

omit [Fintype V] in
theorem repair (w : Scale q u y z) (h : Parade q u y z b d k e R Y L) {A : Finset I}
    (ha : 2^(4*(k/u^6))*A.card ≤ 93*Fintype.card I) :
    32*(q*z^d)*(A.biUnion (fun i => (Y i).biUnion (L i))).card ≤ e := by
  let M := k/u^6
  have hk : k ≤ 2^M*q := by
    have h₀ := (Nat.div_lt_iff_lt_mul (pow_pos w.up 6)).mp (Nat.lt_succ_self (k/u^6))
    exact h₀.le.trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=M)) (w.uq (by decide)))
  have h₁ : 32*(q*z^d)*(93*(k*y^92)) ≤ q^32*2^M := by
    have hq := w.high
    have h₀ : 93 ≤ q := (w.low (by decide)).trans w.yq'
    refine (Nat.mul_le_mul (Nat.mul_le_mul (show 32 ≤ q by omega) (Nat.mul_le_mul_left _
      ((w.towers (by have := h.slim; omega)).trans w.yq')))
      (Nat.mul_le_mul h₀ (Nat.mul_le_mul hk (w.yq (by decide))))).trans ?_
    rw [show q*(q*q)*(q*(2^M*q*q))=q^6*2^M by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w.qp (by decide))
  have h₂ := Nat.mul_le_mul_left (2^M) h.count
  have h₃ : 2^M*(2^M*e) ≤ 2^(4*M)*e := by
    rw [←mul_assoc,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.mul_le_mul_left _ (dict_bound A _ (k*y^92) (fun i _ =>
    (dict_bound (Y i) (L i) _ (h.short i)).trans (Nat.mul_le_mul_right _ (h.width i).1)))).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(4*M) by positivity)
  change 2^(4*M)*A.card ≤ _ at ha
  change 2^M*(q^32*Fintype.card I) ≤ 2^M*(2^M*e) at h₂
  linarith only [Nat.mul_le_mul_right (32*(q*z^d)*(k*y^92)) ha,
    Nat.mul_le_mul_right (Fintype.card I) h₁,h₂,h₃]

theorem wall_full (w : Scale q u y z) : Wall q u y z := by
  intro I V W _ _ b d k e R Y L h
  obtain ⟨X,hx,A,ha,S,hs⟩ := drills w h 93 (by decide)
  let U := (univ \ A).biUnion (fun i => (Y i).biUnion (L i))
  have hu : 32*(q*z^d)*U.card ≤ e := repair w h ha
  refine ⟨X ∪ U,?_,?_⟩
  · linarith only [hx,hu,Nat.mul_le_mul_left (2048*(q*z^d)) (card_union_le X U),
      Nat.zero_le e]
  intro i
  by_cases hi : i ∈ A
  · obtain ⟨h₀,h₁,h₂⟩ := hs i hi
    have h₃ : quota z ^93 ≤ y := (Nat.pow_le_pow_right
      (show 0 < quota z by have := (quota_rate w).1; omega) (by decide : 93 ≤ 100)).trans
      (quota_rate w).2
    refine ⟨S i,h₀,h₁.trans (Nat.mul_le_mul_right _ h₃),?_⟩
    intro j hj x hx
    by_cases hm : x ∈ X
    · exact mem_union_left _ hm
    have h₄ : 0 < (L i j \ X).card := card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hm⟩⟩
    have h₅ := (Nat.le_mul_of_pos_right _ h₄).trans ((h₂ _ hj).trans (h.short _ _ (h₀ hj)))
    exact (not_lt.mpr h₅ (Nat.pow_lt_pow_right (w.low (by decide : 2 ≤ 100000000)) (by decide))).elim
  exact ⟨Y i,Subset.rfl,Nat.le_mul_of_pos_left _ w.yp,fun j hj x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨mem_univ _,hi⟩,
      mem_biUnion.mpr ⟨j,hj,hx⟩⟩)⟩
end Drills

/- Finish by splitting at the intermediate degree threshold, peeling
with costs proportional to original degree, and applying the common obstruction. -/
section Last
variable [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
  {E : Finset (V × V)} {q u y z C M D : ℕ}

theorem close_stage (w : Scale q u y z) (hm : M ≤ z)
    (h : Ticket q C M (u^2) D E G F) (hg : ∀ i, val G i ≤ q*z^8000) :
    Stage q z 8000 5000000 G F (cheap F (q^2*z^(8000+2))) (fun _ => True) := by
  let P := q^2*z^(8000+2)
  have hz := w.big
  have hz' : 0 < z := by omega
  have hq := w.qp
  have h₁ : P ≤ q^256 := by
    refine (Nat.mul_le_mul_left _ ((w.towers (by decide)).trans w.yq')).trans ?_
    rw [←pow_succ]
    exact Nat.pow_le_pow_right hq (by decide)
  have h₂ : 64*(q*z^8000)*(2*(M*q)) ≤ P := by
    have h₀ := Nat.mul_le_mul (show 128 ≤ z by omega) hm
    unfold P
    rw [pow_add z 8000]
    linarith only [Nat.mul_le_mul_left (q^2*z^8000) h₀]
  refine ⟨by decide,by decide,by decide,fun {i j} _ => Or.inl (hg i),
    fun _ _ _ _ _ h => (h trivial).elim,fun _ h => (h trivial).elim,
    fun i _ h => (not_lt.mpr (hg i) h).elim,
    fun _ _ e => ⟨e.1,e.2.1.trans h₁,e.2.2.trans h₁⟩,fun _ _ e _ => e.2.1,
    bars F P,?_,?_⟩
  · intro l
    have h₀ := (bars_cost (fun i (_ : i ∈ G.support) => hg i) P l).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.budget))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < P by unfold P; positivity)
    linarith only [Nat.mul_le_mul_left 64 h₀,Nat.mul_le_mul_right G.edgeSet.ncard h₂]
  intro l hb S
  refine ⟨⟨l.injective.injOn,fun _ _ _ _ he => picture_link l hb he⟩,?_⟩
  exact fun ⟨j,hj,he⟩ => hb ⟨j,hj,mem_sel.mpr ⟨(mem_sel.mp he).1,h₁.trans_lt (mem_sel.mp he).2⟩⟩

theorem far_stage (w : Scale q u y z) (hm : M ≤ z)
    (h : Ticket q C M (u^2) D E G F) (hg : lightSide G (2*q))
    (hh : ∀ ⦃i j⦄, G.Adj i j → val G i ≤ q*z^1 → q*z^(6000+1+8) ≤ val G j) :
    Stage q z 1 6000 G F (trim F (q^256) (q^2*z^(1+2))) (fun i => q^2*z^(1+2) < val F i) := by
  let P := q^2*z^(1+2)
  have hz := w.big
  have hz' : 0 < z := by omega
  have hq := w.qp
  have h₀ : 2*q ≤ q*z^1 := by rw [pow_one,mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have h₁ : 128*(2*(2*q))*(2*(M*q)) ≤ P := by
    have h₀ : 1024*M ≤ z^(1+2) := (Nat.mul_le_mul (show 1024 ≤ z by omega) hm).trans
      (by rw [←sq]; exact Nat.pow_le_pow_right hz' (by decide : 2 ≤ 1+2))
    unfold P
    linarith only [Nat.mul_le_mul_left (q^2) h₀]
  refine ⟨by decide,by decide,by decide,fun {_ _} e => (hg e).imp
    (fun h => h.trans h₀) (fun h => h.trans h₀),fun _ _ _ hi e _ => hh e hi,
    fun _ h => not_lt.mp h,fun _ _ _ h => h,sdiff_le,?_,bars F (q^256) ∪ hub F P,?_,?_⟩
  · intro x j e he
    obtain ⟨ha,hb⟩ := (sdiff_adj _ _ _ _).mp e
    exact not_lt.mp fun hx => hb ⟨ha.1,hx,he⟩
  · intro l
    have h₂ := (hub_cost (P:=P) (side_price hg) l).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h.budget))
    have h₃ : 128*(picture l ∩ hub F P).card ≤ G.edgeSet.ncard := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < P by unfold P; positivity)
      linarith only [Nat.mul_le_mul_left 128 h₂,Nat.mul_le_mul_right G.edgeSet.ncard h₁]
    have h₄ : 128 ≤ q^2 := (w.low (by decide)).trans (w.yq'.trans (Nat.le_self_pow (by decide) _))
    have h₅ := (Nat.mul_le_mul_right _ h₄).trans (bounded_bars h.large h.fits h.fees l)
    linarith only [h₃,h₅,capacity_add (picture l) (bars F (q^256)) (hub F P)]
  exact fun l hh' S => ⟨trimmed l hh' S,
    fun ⟨i,hi,he⟩ => hh' ⟨i,hi,mem_union_left _ he⟩⟩

theorem thinner (w : Scale q u y z) (h : Local q G) :
    ∃ H ≤ G, G.edgeSet.ncard ≤ 4*H.edgeSet.ncard ∧ (∀ i ∈ H.support, q ≤ 16384*val H i) ∧
      ((∀ i, val H i ≤ q*z^8000) ∨ (∀ ⦃i j⦄, H.Adj i j →
        val H i ≤ q*z^1 → q*z^(6000+1+8) ≤ val H j)) := by
  let B := interior G (fun i => val G i ≤ q*z^8000)
  have hb : B ≤ G := interior_le _ _
  let J := if G.edgeSet.ncard ≤ 2*B.edgeSet.ncard then B else G \ B
  have hj : J ≤ G := by unfold J; split; exact hb; exact sdiff_le
  have he : G.edgeSet.ncard ≤ 2*J.edgeSet.ncard := by
    have := cut_sum hb
    unfold J
    split <;> omega
  obtain ⟨H,hh,hc,hm⟩ := peel J (fun v => q + val G v) 16384
  refine ⟨H,hh.trans hj,?_,fun i hi => (Nat.le_add_right _ _).trans (hm i hi),?_⟩
  · have h₀ := cost_mono hj (fun v => q + val G v)
    have h₁ : cost (fun i => q + val G i) G ≤ 2050*G.edgeSet.ncard := by
      unfold cost
      refine (sum_le_sum (fun i hi => Nat.add_le_add_right (h.1 _ (mem_active.mp hi)).1
        (val G i) |>.trans_eq (by ring : 1024*val G i + val G i = 1025*val G i))).trans ?_
      rw [←mul_sum]
      have := val_total_le G (active G)
      omega
    omega
  by_cases hn : G.edgeSet.ncard ≤ 2*B.edgeSet.ncard
  · left
    have hb' : H ≤ B := by unfold J at hh; rwa [if_pos hn] at hh
    intro i
    by_cases hi : i ∈ H.support
    · obtain ⟨j,he⟩ := (mem_support _).mp hi
      exact (val_mono (hh.trans hj) i).trans (hb' he).2.1
    by_contra! ht
    exact hi ((H.degree_pos_iff_mem_support _).mp (by rw [←val_eq]; exact (Nat.zero_le _).trans_lt ht))
  right
  have hb' : H ≤ G \ B := by unfold J at hh; rwa [if_neg hn] at hh
  have hz := w.big
  have hz' : 0 < z := by omega
  have hq := w.qp
  have h₀ : 16384*(q*z^(6000+1+8)) ≤ q*z^8000 := by
    rw [mul_left_comm]
    refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 16384 ≤ z)).trans ?_)
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hz' (by decide)
  have h₁ : q*z^1 ≤ q*z^(6000+1+8) :=
    Nat.mul_le_mul_left q (Nat.pow_le_pow_right hz' (by decide))
  intro i j e hi
  have h₂ := (mem_support _).mpr ⟨_,e⟩
  have h₃ := (mem_support _).mpr ⟨_,e.symm⟩
  have h₄ : val G i ≤ 16384*val H i := (Nat.le_add_left _ _).trans (hm i h₂)
  have h₅ : val G j ≤ 16384*val H j := (Nat.le_add_left _ _).trans (hm j h₃)
  have h₆ := h₄.trans ((Nat.mul_le_mul_left _ (hi.trans h₁)).trans h₀)
  obtain ⟨hE,hE'⟩ := (sdiff_adj _ _ _ _).mp (hb' e)
  by_contra! ht
  exact hE' ⟨hE,h₆,h₅.trans ((Nat.mul_le_mul_left _ ht.le).trans h₀)⟩

theorem local_closed [Nonempty V] (w : Scale q u y z) (hm : 4*M ≤ z)
    (hp : q^1926 ≤ 2^(q/(2*16384))) (hg : Local q G) (hl : lightSide G (2*q))
    (hh : Hosts F G) : M*q*G.edgeSet.ncard ≤ F.edgeSet.ncard := by
  by_contra! h
  have h₀ := (Nat.zero_le _).trans_lt h
  have hm' : 0 < M := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h₀)
  have he : 0 < G.edgeSet.ncard := Nat.pos_of_mul_pos_left h₀
  obtain ⟨H,hH,h₁,hmin,h₂⟩ := thinner w hg
  obtain ⟨E,o⟩ := orient_any H
  have hc : 16384 ≤ z := (show 16384 ≤ 100000000 by decide).trans w.big
  have hD : threshold q ≤ y^18 := by
    rw [threshold,←mul_assoc,pow_succ']
    exact Nat.mul_le_mul (w.low (by decide)) w.ymax
  have ht : Ticket q 16384 (4*M) (u^2) (threshold q) E H F := by
    have hmx (i) (hi : i ∈ H.support) :=
      (val_mono hH i).trans (hg.1 _ (support_mono hH hi)).2
    have hpos := Nat.pos_of_mul_pos_left (he.trans_le h₁)
    refine ⟨w.high,by decide,by positivity,hm.trans (w.zy.trans w.yq'),o,hmin,
      fits_of_min (by decide) hmin hmx hpos hp,?_,?_,?_⟩
    · intro R hR
      have hf : H.IsContained G := .of_le hH
      exact (hh R hR).imp (fun h => hf.trans h) (fun h => hf.trans h)
    · linarith only [h,Nat.mul_le_mul_left (M*q) h₁]
    intro S hs
    have hs' := (w.uq (by decide : 2 ≤ 16)).trans (Nat.le_self_pow (by decide : 256 ≠ 0) _)
    refine le_trans (card_le_card ?_) (hg.2 S (hs.trans hs'))
    exact fun _ h => mem_part.mpr ⟨hH (mem_part.mp h).1,(mem_part.mp h).2⟩
  have hd : 0 < threshold q := by unfold threshold lg; positivity
  rcases h₂ with h₂|h₂
  · exact barricade w hc hm hd hD ht (close_stage w hm ht h₂) (wall_full w)
  have hl' : lightSide H (2*q) := fun {i j} e => (hl (hH e)).imp
    (fun h => (val_mono hH i).trans h) (fun h => (val_mono hH j).trans h)
  exact barricade w hc hm hd hD ht (far_stage w hm ht hl' h₂) (wall_full w)

theorem local_all : ∀ M : ℕ, ∃ d : ℕ, ∀ q ≥ d,
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin m)),
    Local q G → lightSide G (2*q) → Hosts F G → M*q*G.edgeSet.ncard ≤ F.edgeSet.ncard := by
  intro M
  apply eventually_atTop.mp
  filter_upwards [scales (4*M),pow_slow 1926 (2*16384) (by decide)] with q h hq
  obtain ⟨u,y,z,hm,w⟩ := h
  intro n m G F hg hl hh
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have he : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ i j => exact isEmptyElim i
    simp [he]
  | inr h => exact local_closed w hm hq hg hl hh

end Last

end
end D911

theorem OMA.solution : OMA.R_Erdos911_erdos_911_R1.H2 := by
  intro M
  have hL : D911.LargeMinimum := D911.large (D911.low_of_local D911.local_all) D911.high_done
  obtain ⟨d₀, hd₀⟩ := hL (8 * M)
  refine ⟨2 * d₀ + 4, ?_⟩
  intro n G hn hG
  obtain ⟨m, F, hFS, hF⟩ := D911.min_host G
  have hpos : 0 < 2 * n := by omega
  have hdiv : 2 * n * (G.edgeSet.ncard / (2 * n)) + G.edgeSet.ncard % (2 * n) = G.edgeSet.ncard :=
    Nat.div_add_mod G.edgeSet.ncard (2 * n)
  have hmod : G.edgeSet.ncard % (2 * n) < 2 * n := Nat.mod_lt _ hpos
  obtain ⟨d, hd⟩ : ∃ d, d = G.edgeSet.ncard / (2 * n) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = G.edgeSet.ncard % (2 * n) := ⟨_, rfl⟩
  rw [← hd, ← hr] at hdiv
  rw [← hr] at hmod
  have he4 : 4 * n ≤ G.edgeSet.ncard := by nlinarith [hG, Nat.zero_le (d₀ * n)]
  have h2d : 2 * d * n ≤ G.edgeSet.ncard := by nlinarith [hdiv, Nat.zero_le r]
  have hd0 : d₀ ≤ d := by
    by_contra hlt
    have h1 : d + 1 ≤ d₀ := by omega
    have h2 : 2 * n * (d + 1) ≤ 2 * n * d₀ := Nat.mul_le_mul (le_refl _) h1
    nlinarith [hdiv, hmod, hG, h2]
  have hdge2 : 2 ≤ d := by
    by_contra hlt
    have h1 : d ≤ 1 := by omega
    have h2 : n * d ≤ n * 1 := Nat.mul_le_mul (le_refl _) h1
    nlinarith [hdiv, hmod, he4, h2]
  have h3 : n * 2 ≤ n * d := Nat.mul_le_mul (le_refl _) hdge2
  have he_le : G.edgeSet.ncard ≤ 4 * n * d := by nlinarith [hdiv, hmod, h3, Nat.zero_le (n * d)]
  obtain ⟨H, hHG, hHe, hthick⟩ := D911.peel_half G d h2d
  have hHpos : 0 < H.edgeSet.ncard := by omega
  have hHF : D911.Hosts F H := D911.Hosts.mono hF (SimpleGraph.IsContained.of_le hHG)
  have hLM : 8 * M * d * H.edgeSet.ncard < F.edgeSet.ncard := hd₀ d hd0 n m H F hHpos hthick hHF
  have key1 : G.edgeSet.ncard * G.edgeSet.ncard ≤ (2 * H.edgeSet.ncard) * (4 * n * d) :=
    Nat.mul_le_mul hHe he_le
  have key2 : M * (G.edgeSet.ncard * G.edgeSet.ncard) ≤ n * (8 * M * d * H.edgeSet.ncard) := by
    have h5 : M * (G.edgeSet.ncard * G.edgeSet.ncard) ≤ M * ((2 * H.edgeSet.ncard) * (4 * n * d)) :=
      Nat.mul_le_mul (le_refl M) key1
    have h6 : M * ((2 * H.edgeSet.ncard) * (4 * n * d)) = n * (8 * M * d * H.edgeSet.ncard) := by ring
    exact h5.trans (le_of_eq h6)
  have hn' : n * (8 * M * d * H.edgeSet.ncard) < n * F.edgeSet.ncard := by
    nlinarith [hLM, hn]
  rw [← hFS, sq]
  exact lt_of_le_of_lt key2 hn'
