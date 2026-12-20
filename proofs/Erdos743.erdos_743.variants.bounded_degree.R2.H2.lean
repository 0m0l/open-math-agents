import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2
/-! Leaf-rich tail by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Combines #325115 and #319390 via @science-prince (#301402), over @hackoria (#10811).
Conditional expectation argument adapted from #318818. -/
namespace LeafReduction
open Classical SimpleGraph
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (R : SimpleGraph (Fin n)) (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  I ⊆ Finset.Icc ((n+3)/4) (n/2) → n/20 ≤ I.card →
  ∑ k ∈ I, (k-1) = R.edgeFinset.card →
  let p:= (R.edgeFinset.card : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(R.degree v : ℝ)-p*n| ≤ δ*n) →
  (∀ u v, u ≠ v →
    |((Finset.univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ)-p^2*n| ≤ δ*n) →
  (∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
    n/210 ≤ (Finset.univ.filter (fun v => (T k).degree v = 1)).card) →
  ∃ (M : ℕ → Finset I) (O : ℕ → Finset (Fin n)) (C : I → Finset (Fin n)) (q L : ℕ),
  (0 < q ∧
  (∀ i < n, (M i).card = (O i).card) ∧
  (∀ i < n, ∀ k ∈ M i, 2*((O i ∩ C k).card+L+q) ≤ (M i).card) ∧
  (∀ i < n, ∀ z ∈ O i, 2*(((M i).filter fun k => z ∈ C k).card+L+q) ≤ (M i).card) ∧
  (∑ t : Fin n × (I ⊕ Fin n), ∏ i ∈ Finset.range n, (q +
    Sum.elim (fun k => if i < t.1.val ∧ k ∈ M i then (O i ∩ O t.1.val).card else 0)
      (fun z => if i < t.1.val ∧ z ∈ O i then (M i ∩ M t.1.val).card else 0) t.2))
    < 2^L*q^n) ∧
  (∀ i < n, n ≤ 10^11*(d+1)*(M i).card) ∧
  ∃ (u : ℕ → Fin n) (B : I → Set (Sym2 (Fin n))) (g : (k : I) → Fin k → (Fin n ⊕ ℕ)),
  let D:= fun i => (fun z => s(u i,z)) '' (O i : Set (Fin n))
  (∀ k, B k ⊆ R.edgeSet) ∧ (∀ i < n, D i ⊆ R.edgeSet) ∧
  (∀ k l : I, (k : ℕ) < l → Disjoint (B k) (B l)) ∧
  (∀ i < n, ∀ k, Disjoint (B k) (D i)) ∧
  (∀ i j, i < j → j < n → Disjoint (D i) (D j)) ∧
  (∀ i < n, ∀ k ∈ M i, ∃ v, g k v = .inr i) ∧
  ∀ k : I, Function.Injective (g k) ∧
    (∀ v z, g k v = .inl z → z ∈ C k) ∧
    (∀ v i, g k v = .inr i → i < n ∧ k ∈ M i) ∧
    ∀ e, e ∈ ((T k).map (g k)).edgeSet ↔
      (∃ z ∈ B k, e = Sym2.map Sum.inl z) ∨
      ∃ i < n, k ∈ M i ∧ e = s(.inl (u i), .inr i)
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (K : Type) [Fintype K] [DecidableEq K] (M : ℕ → Finset K)
    (O : ℕ → Finset (Fin n)) (C : K → Finset (Fin n)) (q L : ℕ),
  (0 < q ∧
  (∀ i < n, (M i).card = (O i).card) ∧
  (∀ i < n, ∀ k ∈ M i, 2*((O i ∩ C k).card+L+q) ≤ (M i).card) ∧
  (∀ i < n, ∀ z ∈ O i, 2*(((M i).filter fun k => z ∈ C k).card+L+q) ≤ (M i).card) ∧
  (∑ t : Fin n × (K ⊕ Fin n), ∏ i ∈ Finset.range n, (q +
    Sum.elim (fun k => if i < t.1.val ∧ k ∈ M i then (O i ∩ O t.1.val).card else 0)
      (fun z => if i < t.1.val ∧ z ∈ O i then (M i ∩ M t.1.val).card else 0) t.2))
    < 2^L*q^n) →
  ∃ f : ℕ → K → Fin n, (∀ i < n, Set.InjOn (f i) (M i) ∧ (M i).image (f i) = O i ∧
    ∀ k ∈ M i, f i k ∉ C k) ∧
  ∀ k i j, i < j → j < n → k ∈ M i → k ∈ M j → f i k ≠ f j k
lemma edgeImage {X Y Z : Type} (T : SimpleGraph X) (g : X → Y) (f : Y → Z)
    (hg : Function.Injective g) (hi : Function.Injective (f ∘ g)) (e : Sym2 Z) :
    e ∈ (T.map (f ∘ g)).edgeSet ↔ ∃ a ∈ (T.map g).edgeSet, Sym2.map f a = e:= by
  have h1:= SimpleGraph.edgeSet_map (⟨g,hg⟩ : X ↪ Y) T
  have h2:= SimpleGraph.edgeSet_map (⟨f ∘ g,hi⟩ : X ↪ Z) T
  change (T.map g).edgeSet = (Sym2.map g) '' T.edgeSet at h1
  change (T.map (f ∘ g)).edgeSet = (Sym2.map (f ∘ g)) '' T.edgeSet at h2
  rw [h1,h2,Sym2.map_comp]
  change _ ↔ e ∈ (Sym2.map f) '' ((Sym2.map g) '' T.edgeSet)
  rw [Set.image_image]
  rfl
lemma centreEq {n : ℕ} {c x y : Fin n} (he : s(c,x) = s(c,y)) : x = y:= by
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h1,h2⟩
  · exact h
  · exact h2.trans h1
lemma tagInjection {n k : ℕ} (g : Fin k → Fin n ⊕ ℕ)
    (C : Finset (Fin n)) (a : ℕ → Fin n) (P : ℕ → Prop)
    (hg : Function.Injective g)
    (hc : ∀ v z, g v = .inl z → z ∈ C)
    (hp : ∀ v i, g v = .inr i → i < n ∧ P i)
    (ha : ∀ i < n, P i → a i ∉ C)
    (hd : ∀ i j, i < j → j < n → P i → P j → a i ≠ a j) :
    Function.Injective (Sum.elim id a ∘ g):= by
  intro v w he
  apply hg
  simp only [Function.comp_apply] at he
  cases hv : g v with
  | inl x =>
    cases hw : g w with
    | inl y =>
      rw [hv,hw] at he
      exact congrArg Sum.inl (show x = y from he)
    | inr i =>
      rw [hv,hw] at he
      change x = a i at he
      exact (ha i (hp w i hw).1 (hp w i hw).2 (he ▸ hc v x hv)).elim
  | inr i =>
    obtain ⟨hi,hpi⟩ := hp v i hv
    cases hw : g w with
    | inl y =>
      rw [hv,hw] at he
      change a i = y at he
      exact (ha i hi hpi (he.symm ▸ hc w y hw)).elim
    | inr j =>
      obtain ⟨hj,hpj⟩ := hp w j hw
      rw [hv,hw] at he
      change a i = a j at he
      rcases Nat.lt_trichotomy i j with hij|hij|hij
      · exact (hd i j hij hj hpi hpj he).elim
      · rw [hij]
      · exact (hd j i hij hi hpj hpi he.symm).elim
theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H2:= by
  intro h1 h2 d hd
  obtain ⟨δ,hδ,N,hN⟩ := h1 d hd
  refine ⟨δ,hδ,N+1,?_⟩
  intro n hn R I T hs hsize he _heven p hlo hhi hr hc ht
  have hpos : 0 < n:= by omega
  obtain ⟨M,O,C,q,L,hrules,_hsize,u,B,g,hB,hD,hBB,hBD,hDD,_htags,hg⟩ :=
    hN n (by omega) hpos R I T hs hsize he hlo hhi hr hc ht
  obtain ⟨a,ha,hdiff⟩ := h2 n hpos I M O C q L hrules
  let D:= fun i => (fun z => s(u i,z)) '' (O i : Set (Fin n))
  let φ:= fun k : I => Sum.elim id (fun i => a i k)
  let f:= fun k : I => φ k ∘ g k
  have hinj : ∀ k, Function.Injective (f k):= by
    intro k
    exact tagInjection (g k) (C k) (fun i => a i k) (fun i => k ∈ M i)
      (hg k).1 (hg k).2.1 (hg k).2.2.1 (fun i hi => (ha i hi).2.2 k) (hdiff k)
  have hchosen : ∀ i < n, ∀ k ∈ M i, s(u i,a i k) ∈ D i:= by
    intro i hi k hk
    refine ⟨a i k,?_,rfl⟩
    change a i k ∈ O i
    rw [← (ha i hi).2.1]
    exact Finset.mem_image_of_mem _ hk
  have hmap : ∀ (k : I) e, e ∈ ((T k).map (f k)).edgeSet →
      e ∈ B k ∨ ∃ i < n, k ∈ M i ∧ e ∈ D i ∧ e = s(u i,a i k):= by
    intro k e hk
    rw [show f k = φ k ∘ g k from rfl,edgeImage (T k) (g k) (φ k) (hg k).1 (hinj k)] at hk
    obtain ⟨w,hw,rfl⟩ := hk
    rcases ((hg k).2.2.2 w).mp hw with ⟨z,hz,rfl⟩|⟨i,hi,hm,rfl⟩
    · have hid : Sym2.map (φ k) (Sym2.map Sum.inl z) = z:= by induction z; rfl
      exact .inl (hid.symm ▸ hz)
    · exact .inr ⟨i,hi,hm,hchosen i hi k hm,rfl⟩
  refine ⟨f,hinj,?_,?_⟩
  · intro k
    apply edgeSet_subset_edgeSet.mp
    intro e hk
    rcases hmap k e hk with h|⟨i,hi,_,h,_⟩
    · exact hB k h
    · exact hD i hi h
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro e hk hl
    rcases hmap k e hk with h|⟨i,hi,hm,he',hki⟩ <;>
      rcases hmap l e hl with h'|⟨j,hj,hm',he'',hlj⟩
    · exact Set.disjoint_left.mp (hBB k l hkl) h h'
    · exact Set.disjoint_left.mp (hBD j hj k) h he''
    · exact Set.disjoint_left.mp (hBD i hi l) h' he'
    · rcases Nat.lt_trichotomy i j with hij|hij|hij
      · exact Set.disjoint_left.mp (hDD i j hij hj) he' he''
      · subst j
        have hEq:= (ha i hi).1 hm hm' (centreEq (hki.symm.trans hlj))
        exact Nat.ne_of_lt hkl (congrArg Subtype.val hEq)
      · exact Set.disjoint_left.mp (hDD j i hij hi) he'' he'
end LeafReduction
section
open Finset SimpleGraph
open scoped Classical
namespace Cap03
lemma geometric {n q a : ℕ} (hq : 0 < q) (p : ℕ → ℕ)
    (cap : ∑ i ∈ range n, p i ≤ a*q) :
    ∏ i ∈ range n, (q + p i) ≤ 4^a * q^n:= by
  have qp : (0:ℝ) < q:= by exact_mod_cast hq
  have tot : ∑ i ∈ range n, (p i : ℝ) / q ≤ a:= by
    rw [← Finset.sum_div, div_le_iff₀ qp]
    exact_mod_cast cap
  have e4 : Real.exp 1 ≤ 4:= Real.exp_one_lt_d9.le.trans (by norm_num)
  have ee : Real.exp (a : ℝ) ≤ 4^a:= by
    simpa only [Real.exp_nat_mul, mul_one] using
      (show Real.exp ((a:ℝ)*1) ≤ 4^a by rw [Real.exp_nat_mul]; gcongr)
  have key (i : ℕ) : (q:ℝ) + p i ≤ Real.exp ((p i : ℝ) / q) * q:= by
    have h:= mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((p i : ℝ)/q)) qp.le
    rwa [add_mul, div_mul_cancel₀ _ qp.ne', one_mul, add_comm] at h
  have bound : ∏ i ∈ range n, ((q:ℝ) + p i) ≤ 4^a * (q:ℝ)^n:= by
    calc
      _ ≤ ∏ i ∈ range n, Real.exp ((p i : ℝ)/q)*q :=
        prod_le_prod (fun _ _ => by positivity) fun i _ => key i
      _ = Real.exp (∑ i ∈ range n, (p i : ℝ)/q) * (q:ℝ)^n:= by
        rw [prod_mul_distrib, Real.exp_sum, prod_const, card_range]
      _ ≤ _:= mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr tot).trans ee) (by positivity)
  exact_mod_cast bound
lemma budget {X : Type} [Fintype X] {n q a : ℕ} (hq : 0 < q)
    (few : Fintype.card X < 4^a) (p : X → ℕ → ℕ)
    (cap : ∀ x, ∑ i ∈ range n, p x i ≤ a*q) :
    ∑ x, ∏ i ∈ range n, (q + p x i) < 2^(4*a) * q^n:= by
  calc
    _ ≤ ∑ _x : X, 4^a * q^n:= sum_le_sum fun x _ => geometric hq (p x) (cap x)
    _ = Fintype.card X * (4^a * q^n):= by simp
    _ < 4^a * (4^a * q^n):= Nat.mul_lt_mul_of_pos_right few (by positivity)
    _ = _:= by rw [← mul_assoc, ← mul_pow, pow_mul]; norm_num
lemma quadr {a : ℕ} (ha : 12 ≤ a) : 2*a^2 < 2^a:= by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith
lemma countTests {n a b : ℕ} (ha : 12 ≤ a) (hb : b ≤ a) (hn : n ≤ b*a)
    {K : Type} [Fintype K] (hk : Fintype.card K ≤ n) :
    Fintype.card (Fin n × (K ⊕ Fin n)) < 4^a:= by
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have n2 : n ≤ a^2:= by rw [sq]; exact hn.trans (Nat.mul_le_mul_right _ hb)
  have u:= quadr ha
  calc
    _ ≤ a^2 * (a^2 + a^2):= Nat.mul_le_mul n2 (Nat.add_le_add (hk.trans n2) n2)
    _ ≤ (2*a^2) * (2*a^2):= by nlinarith
    _ < 2^a * 2^a:= Nat.mul_lt_mul_of_lt_of_lt u u
    _ = _:= by rw [← mul_pow]; norm_num
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
def Cut {k : ℕ} (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (P : Fin k → Fin k) : Prop :=
  Set.InjOn P A ∧ ∀ x ∈ A, P x ∉ A ∧ ∀ y, G.Adj x y ↔ y = P x
lemma pendant {d k : ℕ} (G : SimpleGraph (Fin k)) (deg : G.maxDegree ≤ d)
    (r : ℕ) (S : Finset (Fin k)) (hs : ∀ x ∈ S, G.degree x = 1)
    (enough : r*(d+1) ≤ S.card) :
    ∃ (A : Finset (Fin k)) (P : Fin k → Fin k), A ⊆ S ∧ A.card = r ∧ Cut G A P:= by
  induction r generalizing S with
  | zero => exact ⟨∅, id, empty_subset _, rfl, Function.injective_id.injOn, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at enough
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y,hxy,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hs x hx)
    let D:= insert y (G.neighborFinset y)
    have yd : y ∈ D:= mem_insert_self _ _
    have xd : x ∈ D:= mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm)
    have bd : D.card ≤ d+1:= by
      refine (card_insert_le _ _).trans ?_
      rw [card_neighborFinset_eq_degree]
      exact Nat.add_le_add_right ((G.degree_le_maxDegree y).trans deg) _
    have big : r*(d+1) ≤ (S \ D).card:= by
      have : S.card ≤ (S \ D).card + D.card:= card_le_card_sdiff_add_card
      omega
    obtain ⟨A,P,sub,size,inj,H⟩ := ih (S \ D) (fun z hz => hs z (mem_sdiff.mp hz).1) big
    have avoid : ∀ z ∈ A, z ∉ D:= fun z hz => (mem_sdiff.mp (sub hz)).2
    have nx : x ∉ A:= fun h => avoid x h xd
    have ny : y ∉ A:= fun h => avoid y h yd
    have off : ∀ z ∈ A, P z ≠ y:= by
      intro z hz e
      exact avoid z hz (mem_insert_of_mem ((G.mem_neighborFinset y z).mpr
        (((H z hz).2 y).mpr e.symm).symm))
    have away : ∀ z ∈ A, P z ≠ x:= by
      intro z hz e
      exact ny ((uniq z (((H z hz).2 x).mpr e.symm).symm) ▸ hz)
    let Q:= Function.update P x y
    have qx : Q x = y:= Function.update_self _ _ _
    have qa : ∀ z ∈ A, Q z = P z:= fun z hz =>
      Function.update_of_ne (show z ≠ x from fun e => nx (e ▸ hz)) _ _
    refine ⟨insert x A, Q, insert_subset hx (sub.trans sdiff_subset),
      by rw [card_insert_of_notMem nx,size], ?_, ?_⟩
    · intro v hv w hw h
      rcases mem_insert.mp hv with ev|hvA <;> rcases mem_insert.mp hw with ew|hwA
      · exact ev.trans ew.symm
      · subst v; exact (off w hwA ((qa w hwA).symm.trans (h.symm.trans qx))).elim
      · subst w; exact (off v hvA ((qa v hvA).symm.trans (h.trans qx))).elim
      · exact inj hvA hwA ((qa v hvA).symm.trans (h.trans (qa w hwA)))
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · rw [qx]
        exact ⟨by simp [ny,hxy.ne.symm],fun w => ⟨uniq w,fun e => e.symm ▸ hxy⟩⟩
      · rw [qa v hv]
        exact ⟨by simp [away v hv,(H v hv).1],(H v hv).2⟩
def scale (d : ℕ):= 10^14*(d+1)
lemma parameters {n d : ℕ} (hn : scale d ^ 2 ≤ n) :
    ∃ a : ℕ, 12 ≤ a ∧ scale d ≤ a ∧ n ≤ scale d * a ∧
    (100000*a)*(d+1) ≤ n/210 ∧ a = n / scale d + 1:= by
  have big : 10^14 ≤ scale d:= by unfold scale; omega
  have pos : 0 < scale d:= by omega
  let a:= n / scale d + 1
  have large : scale d ≤ n / scale d:= (Nat.le_div_iff_mul_le pos).2 (by simpa [sq] using hn)
  have half : a ≤ 2*(n / scale d):= by unfold a; omega
  have h : a * scale d ≤ 2*n:= by
    calc
      _ ≤ 2*(n / scale d)*scale d:= Nat.mul_le_mul_right _ half
      _ ≤ _:= by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  refine ⟨a, by unfold a; omega, by unfold a; omega, (Nat.lt_mul_div_succ n pos).le, ?_, rfl⟩
  unfold scale at h
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 210)).mpr
  nlinarith only [h, Nat.zero_le n, Nat.zero_le (a*d), Nat.zero_le a]
lemma smallTrees {n : ℕ} (I : Finset ℕ) (hn : 400 ≤ n)
    (sub : I ⊆ Icc ((n+3)/4) (n/2)) (many : n/20 ≤ I.card) :
    ∃ J ⊆ I, J.card = n/32 ∧ ∀ k ∈ J, k ≤ n/2 - n/64:= by
  let U:= Ioc (n/2 - n/64) (n/2)
  have b : U.card ≤ n/64:= by unfold U; rw [Nat.card_Ioc]; omega
  have c : I.card ≤ (I \ U).card + U.card:= card_le_card_sdiff_add_card
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq (show n/32 ≤ (I \ U).card by omega)
  refine ⟨J,hj.trans sdiff_subset,hc,?_⟩
  intro k hk
  have ⟨hk1,hk2⟩ := mem_sdiff.mp (hj hk)
  exact le_of_not_gt fun h => hk2 (mem_Ioc.mpr ⟨h,(mem_Icc.mp (sub hk1)).2⟩)
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
variable {n : ℕ}
def pool (W : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Sym2 (Fin n)) :=
  (W i).image fun z => s(i,z)
lemma fill (m : Fin n → ℕ) (W : Fin n → Finset (Fin n))
    (cut : ∀ S : Finset (Fin n), ∑ i ∈ S, m i ≤ (S.biUnion (pool W)).card) :
    ∃ O : Fin n → Finset (Fin n), (∀ i, O i ⊆ W i) ∧
      (∀ i, (O i).card = m i) ∧
      ∀ i j, i ≠ j → Disjoint (pool O i) (pool O j):= by
  let X:= Σ i : Fin n, Fin (m i)
  let N : X → Finset (Sym2 (Fin n)):= fun x => pool W x.1
  have hall : ∀ A : Finset X, A.card ≤ (A.biUnion N).card:= by
    intro A
    let S:= A.image Sigma.fst
    have sub : A ⊆ S.sigma (fun i => (univ : Finset (Fin (m i)))) :=
      fun x hx => mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
    have h:= card_le_card sub
    rw [card_sigma] at h
    simp only [card_univ, Fintype.card_fin] at h
    refine h.trans ((cut S).trans (card_le_card ?_))
    intro e he
    obtain ⟨i,hi,hie⟩ := mem_biUnion.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨x,hx,hie⟩
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have pick (i : Fin n) (a : Fin (m i)) : ∃ z ∈ W i, s(i,z) = f ⟨i,a⟩ :=
    mem_image.mp (hmem ⟨i,a⟩)
  choose z hz he using pick
  let O:= fun i => univ.image (z i)
  refine ⟨O, ?_, ?_, ?_⟩
  · intro i w hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact hz i a
  · intro i
    have inj : Function.Injective (z i):= by
      intro a b h
      have p : f ⟨i,a⟩ = f ⟨i,b⟩ := by rw [← he, ← he, h]
      exact (Sigma.mk.inj (hf p)).2 |> eq_of_heq
    unfold O
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,eq⟩ := mem_image.mp hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [he,he] at eq
    exact ne (congrArg Sigma.fst (hf eq)).symm
def extn {X : Type} (F : Fin n → Finset X) (i : ℕ) : Finset X :=
  if h : i < n then F ⟨i,h⟩ else ∅
@[simp] lemma extn_val {X : Type} (F : Fin n → Finset X) (i : Fin n) :
    extn F i.val = F i:= by simp [extn]
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
variable {V : Type} [Fintype V] [DecidableEq V]
def crossing (D : V → Finset V) (T S : Finset V) : ℕ :=
  ∑ i ∈ T, (D i ∩ S).card
omit [Fintype V] in
lemma crossing_in (D : V → Finset V) (T S : Finset V) :
    ∑ j ∈ S, (T.filter fun k => j ∈ D k).card = crossing D T S:= by
  unfold crossing
  have h (k : V) : D k ∩ S = S.filter (fun j => j ∈ D k):= by
    ext j
    simp [and_comm]
  simp_rw [h,Finset.card_filter]
  rw [Finset.sum_comm]
lemma cutBounds (D : V → Finset V) (t : ℕ)
    (paths : ∀ i j, i ≠ j → 2*t ≤ ((D i).filter fun k => j ∈ D k).card)
    (T S : Finset V) (h : IsCompl T S) :
    min T.card S.card * t ≤ crossing D T S:= by
  have bound (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ S) :
      2*t ≤ (D i ∩ S).card + (T.filter fun k => j ∈ D k).card:= by
    have ne : i ≠ j:= fun e => Finset.disjoint_left.mp h.disjoint hi (e.symm ▸ hj)
    refine (paths i j ne).trans (le_trans (card_le_card ?_) (card_union_le _ _))
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
    have hv : k ∈ T ⊔ S:= by rw [h.sup_eq_top]; exact mem_univ _
    rcases mem_union.mp hv with kt|ks
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨kt,hk2⟩))
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hk1,ks⟩))
  have key:= Finset.sum_le_sum (s:= T) fun i hi =>
    Finset.sum_le_sum (s:= S) fun j hj => bound i hi j hj
  simp only [sum_add_distrib, sum_const, smul_eq_mul, crossing_in] at key
  rw [← Finset.mul_sum] at key
  change T.card * (S.card * (2*t)) ≤
    S.card * crossing D T S + T.card * crossing D T S at key
  by_cases z : S.card+T.card = 0
  · have : min T.card S.card = 0:= by omega
    simp [this]
  apply Nat.le_of_mul_le_mul_left (c:= S.card + T.card) _ (by omega)
  rw [add_mul _ _ (crossing _ _ _)]
  apply le_trans _ key
  calc
    _ = S.card * min T.card S.card * t + T.card * min T.card S.card * t:= by ring
    _ ≤ S.card * T.card * t + T.card * S.card * t:= by gcongr <;> simp
    _ = _:= by ring
variable {n : ℕ}
def reversible (U W : Fin n → Finset (Fin n)) (i : Fin n) :=
  (U i).filter fun j => i ∈ W j
lemma sufficient (U W : Fin n → Finset (Fin n)) (m : Fin n → ℕ) (t : ℕ)
    (sub : ∀ i, U i ⊆ W i)
    (sep : ∀ i j, i ≠ j → Disjoint (pool U i) (pool U j))
    (supply : ∑ i, m i ≤ ∑ i, (U i).card)
    (below : ∀ i, m i ≤ (U i).card + t)
    (above : ∀ i, (U i).card ≤ m i + t)
    (paths : ∀ i j, i ≠ j →
      2*t ≤ ((reversible U W i).filter fun k => j ∈ reversible U W k).card)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, m i ≤ (S.biUnion (pool W)).card:= by
  let D:= reversible U W
  let T:= Sᶜ
  have cc : IsCompl T S:= isCompl_compl.symm
  have b:= cutBounds D t paths T S cc
  let V:= fun i => if i ∈ S then U i else D i ∩ S
  have vs (i) : V i ⊆ U i:= by
    unfold V
    split
    · exact Subset.rfl
    · exact inter_subset_left.trans (filter_subset _ _)
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (pool V):= by
    intro i _ j _ hij
    exact (sep i j hij).mono (image_mono (fun x => s(i,x)) (vs i)) (image_mono (fun x => s(j,x)) (vs j))
  have contain : univ.biUnion (pool V) ⊆ S.biUnion (pool W):= by
    intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    by_cases hi : i ∈ S
    · exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,sub i (vs i hj),rfl⟩⟩
    · rw [show V i = D i ∩ S by simp [V,hi]] at hj
      obtain ⟨hd,hjs⟩ := mem_inter.mp hj
      exact mem_biUnion.mpr ⟨j,hjs,mem_image.mpr ⟨i,(mem_filter.mp hd).2,Sym2.eq_swap⟩⟩
  have cv (i : Fin n) : (pool V i).card = (V i).card :=
    card_image_of_injective _ (fun _ _ h =>
      LeafReduction.centreEq h)
  have eqS : ∑ i ∈ S, (V i).card = ∑ i ∈ S, (U i).card :=
    sum_congr rfl fun i hi => by simp [V,hi]
  have eqT : ∑ i ∈ T, (V i).card = crossing D T S :=
    sum_congr rfl fun i hi => by simp [V,mem_compl.mp hi]
  have av:= card_le_card contain
  rw [card_biUnion dis] at av
  simp_rw [cv] at av
  rw [← sum_add_sum_compl S,eqS,eqT] at av
  apply le_trans _ av
  rcases le_total S.card T.card with le|le
  · rw [min_eq_right le] at b
    have low:= sum_le_sum (s:= S) fun i _ => below i
    rw [sum_add_distrib,sum_const,smul_eq_mul] at low
    exact low.trans (Nat.add_le_add_left b _)
  · rw [min_eq_left le] at b
    have high:= sum_le_sum (s:= T) fun i _ => above i
    rw [sum_add_distrib,sum_const,smul_eq_mul] at high
    rw [← sum_add_sum_compl S,← sum_add_sum_compl S (fun i => (U i).card)] at supply
    change (∑ i ∈ S, m i) + ∑ i ∈ T, m i ≤
      (∑ i ∈ S, (U i).card) + ∑ i ∈ T, (U i).card at supply
    omega
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
variable {n k : ℕ}
def tags (A : Finset (Fin k)) (P : Fin k → Fin k) (f : Fin k → Fin n) :=
  A.image (fun x => f (P x))
def core (A : Finset (Fin k)) (f : Fin k → Fin n) :=
  (univ \ A).image f
def body (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (f : Fin k → Fin n) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ x y, G.Adj x y ∧ x ∉ A ∧ y ∉ A ∧ e = s(f x, f y)}
def label (A : Finset (Fin k)) (P : Fin k → Fin k) (f : Fin k → Fin n)
    (x : Fin k) : Fin n ⊕ ℕ:= if x ∈ A then .inr (f (P x)).val else .inl (f x)
lemma encoding {G : SimpleGraph (Fin k)} {A : Finset (Fin k)} {P : Fin k → Fin k}
    {f : Fin k → Fin n} (h : Cut G A P) (inj : Set.InjOn f (↑(univ \ A) : Set (Fin k))) :
    Function.Injective (label A P f) ∧
    (∀ i ∈ tags A P f, ∃ x, label A P f x = .inr i.val) ∧
    (∀ x z, label A P f x = .inl z → z ∈ core A f) ∧
    (∀ x i, label A P f x = .inr i → ∃ j ∈ tags A P f, j.val = i) ∧
    ∀ e, e ∈ (G.map (label A P f)).edgeSet ↔
      (∃ z ∈ body G A f, e = Sym2.map Sum.inl z) ∨
      ∃ i ∈ tags A P f, e = s(.inl i, .inr i.val):= by
  have good {x : Fin k} (hx : x ∉ A) : x ∈ univ \ A :=
    mem_sdiff.mpr ⟨mem_univ _,hx⟩
  have hi : Function.Injective (label A P f):= by
    intro x y eq
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [label,hx,hy] at eq
    · apply h.1 hx hy
      apply inj (good (h.2 x hx).1) (good (h.2 y hy).1)
      exact Fin.ext eq
    · exact inj (good hx) (good hy) eq
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · intro i hi'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    exact ⟨x,by simp [label,hx]⟩
  · intro x z eq
    by_cases hx : x ∈ A <;> simp [label,hx] at eq
    exact mem_image.mpr ⟨x,good hx,eq⟩
  · intro x i eq
    by_cases hx : x ∈ A <;> simp [label,hx] at eq
    exact ⟨_,mem_image_of_mem (fun v => f (P v)) hx,eq⟩
  · intro e
    have map:= SimpleGraph.edgeSet_map (⟨label A P f,hi⟩ : Fin k ↪ Fin n ⊕ ℕ) G
    change (G.map (label A P f)).edgeSet = (Sym2.map (label A P f)) '' G.edgeSet at map
    rw [map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      induction a using Sym2.inductionOn with
      | _ x y =>
        change G.Adj x y at ha
        by_cases hx : x ∈ A
        · have hy:= ((h.2 x hx).2 y).mp ha
          subst y
          refine Or.inr ⟨_,mem_image_of_mem (fun v => f (P v)) hx,?_⟩
          simp only [Sym2.map_mk,label,if_pos hx,if_neg (h.2 x hx).1,Sym2.eq_swap]
        by_cases hy : y ∈ A
        · have hz:= ((h.2 y hy).2 x).mp ha.symm
          subst x
          exact Or.inr ⟨_,mem_image_of_mem (fun v => f (P v)) hy,by simp [label,hx,hy]⟩
        exact Or.inl ⟨_,⟨x,y,ha,hx,hy,rfl⟩,by simp [label,hx,hy]⟩
    · rintro (⟨z,⟨x,y,hxy,hx,hy,rfl⟩,rfl⟩|⟨i,hi',rfl⟩)
      · exact ⟨s(x,y),hxy,by simp [label,hx,hy]⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
        exact ⟨s(P x,x),(((h.2 x hx).2 _).mpr rfl).symm,by simp [label,hx,(h.2 x hx).1]⟩
variable {I : Finset ℕ}
def members (A : (k : I) → Finset (Fin k)) (P : (k : I) → Fin k → Fin k)
    (f : (k : I) → Fin k → Fin n) (i : Fin n) :=
  (univ : Finset I).filter fun k => i ∈ tags (A k) (P k) (f k)
@[simp] lemma mem_members (A : (k : I) → Finset (Fin k)) (P : (k : I) → Fin k → Fin k)
    (f : (k : I) → Fin k → Fin n) (i : Fin n) (k : I) :
    k ∈ members A P f i ↔ i ∈ tags (A k) (P k) (f k):= by simp [members]
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
def Goal (d n : ℕ) (R : SimpleGraph (Fin n)) (I : Finset ℕ)
    (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ (M : ℕ → Finset I) (O : ℕ → Finset (Fin n)) (C : I → Finset (Fin n)) (q L : ℕ),
  (0 < q ∧
  (∀ i < n, (M i).card = (O i).card) ∧
  (∀ i < n, ∀ k ∈ M i, 2*((O i ∩ C k).card+L+q) ≤ (M i).card) ∧
  (∀ i < n, ∀ z ∈ O i, 2*(((M i).filter fun k => z ∈ C k).card+L+q) ≤ (M i).card) ∧
  (∑ t : Fin n × (I ⊕ Fin n), ∏ i ∈ Finset.range n, (q +
    Sum.elim (fun k => if i < t.1.val ∧ k ∈ M i then (O i ∩ O t.1.val).card else 0)
      (fun z => if i < t.1.val ∧ z ∈ O i then (M i ∩ M t.1.val).card else 0) t.2))
    < 2^L*q^n) ∧
  (∀ i < n, n ≤ 10^11*(d+1)*(M i).card) ∧
  ∃ (u : ℕ → Fin n) (B : I → Set (Sym2 (Fin n))) (g : (k : I) → Fin k → (Fin n ⊕ ℕ)),
  let D:= fun i => (fun z => s(u i,z)) '' (O i : Set (Fin n))
  (∀ k, B k ⊆ R.edgeSet) ∧ (∀ i < n, D i ⊆ R.edgeSet) ∧
  (∀ k l : I, (k : ℕ) < l → Disjoint (B k) (B l)) ∧
  (∀ i < n, ∀ k, Disjoint (B k) (D i)) ∧
  (∀ i j, i < j → j < n → Disjoint (D i) (D j)) ∧
  (∀ i < n, ∀ k ∈ M i, ∃ v, g k v = .inr i) ∧
  ∀ k : I, Function.Injective (g k) ∧
    (∀ v z, g k v = .inl z → z ∈ C k) ∧
    (∀ v i, g k v = .inr i → i < n ∧ k ∈ M i) ∧
    ∀ e, e ∈ ((T k).map (g k)).edgeSet ↔
      (∃ z ∈ B k, e = Sym2.map Sum.inl z) ∨
      ∃ i < n, k ∈ M i ∧ e = s(.inl (u i), .inr i)
end Cap03
open SimpleGraph Finset
open scoped Classical
namespace Cap03
variable {n : ℕ}
noncomputable def bad (R : SimpleGraph (Fin n)) (U : Finset (Fin n)) (r : ℕ) :=
  univ.filter fun x => (R.neighborFinset x \ U).card < r
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
variable {k n : ℕ}
def Linked (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) :=
  ∀ H : SimpleGraph (Fin k), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) →
  ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y
lemma link_step {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} {x y : Fin k}
    (lk : Linked G S) (hx : x ∈ S) (xy : G.Adj x y) : Linked G (insert y S):= by
  intro H h
  have old:= lk H fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  have conn : ∀ z ∈ insert y S, H.Reachable x z:= by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact (h x (mem_insert_of_mem hx) _ (mem_insert_self _ _) xy).reachable
    · exact old x hx z hz
  exact fun i hi j hj => (conn i hi).symm.trans (conn j hj)
lemma unique_old {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} {x y : Fin k}
    (tree : G.IsTree) (lk : Linked G S) (hx : x ∈ S) (hy : y ∉ S) (xy : G.Adj x y)
    (z : Fin k) (hz : z ∈ S) (zy : G.Adj z y) : z = x:= by
  by_contra ne
  let H:= G.deleteEdges {s(x,y)}
  have o : H.Reachable x z:= by
    refine lk H ?_ x hx z hz
    intro i hi j hj ij
    refine deleteEdges_adj.mpr ⟨ij,?_⟩
    rintro (e : s(i,j) = s(x,y))
    rcases Sym2.eq_iff.mp e with ⟨_,rfl⟩|⟨rfl,_⟩ <;> contradiction
  have u : H.Adj z y:= by
    refine deleteEdges_adj.mpr ⟨zy,?_⟩
    rintro (e : s(z,y) = s(x,y))
    rcases Sym2.eq_iff.mp e with ⟨h,_⟩|⟨h,_⟩
    · exact ne h
    · exact zy.ne h
  have bridge : ¬ H.Reachable x y:= isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic xy
  exact bridge (o.trans u.reachable)
lemma frontier {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} (tree : G.IsTree)
    (ne : S.Nonempty) (miss : S ≠ univ) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y:= by
  by_contra! h
  obtain ⟨x,hx⟩ := ne
  have walk {u v} (w : G.Walk u v) (hu : u ∈ S) : v ∈ S:= by
    induction w with
    | nil => exact hu
    | @cons a b c ab _ ih =>
      exact ih (by by_contra hb; exact h a hu b hb ab)
  apply miss
  exact eq_univ_of_forall fun v => walk (tree.connected.preconnected x v).some hx
noncomputable def trouble (R : SimpleGraph (Fin n)) (r : ℕ) (S : Finset (Fin k))
    (f : Fin k → Fin n):= S.filter fun x => f x ∈ bad R (S.image f) r
noncomputable def paid (G : SimpleGraph (Fin k)) (R : SimpleGraph (Fin n)) (r : ℕ)
    (S : Finset (Fin k)) (f : Fin k → Fin n) :=
  S ∩ (trouble R r S f).biUnion (fun v => G.neighborFinset v)
lemma paid_bound {G : SimpleGraph (Fin k)} {R : SimpleGraph (Fin n)} {r d b : ℕ}
    {S : Finset (Fin k)} {f : Fin k → Fin n} (deg : G.maxDegree ≤ d)
    (few : (bad R (S.image f) r).card ≤ b) (inj : Set.InjOn f S) :
    (paid G R r S f).card ≤ b*d:= by
  have h : (trouble R r S f).card ≤ b:= by
    apply le_trans _ few
    apply card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2)
    exact inj.mono (by intro x hx; exact (mem_filter.mp hx).1)
  refine (card_le_card inter_subset_right).trans ((card_biUnion_le_card_mul _ _ d ?_).trans
    (Nat.mul_le_mul_right _ h))
  intro x _
  rw [card_neighborFinset_eq_degree]
  exact (G.degree_le_maxDegree _).trans deg
lemma credit {G : SimpleGraph (Fin k)} {R : SimpleGraph (Fin n)} {r : ℕ}
    {S : Finset (Fin k)} {f : Fin k → Fin n} {y : Fin k} {z : Fin n}
    (hy : y ∉ S) (hz : z ∉ bad R (S.image f) r)
    (h : ∀ i ∈ S, (∃ w ∉ S, G.Adj i w) →
      r ≤ (R.neighborFinset (f i) \ S.image f).card + (paid G R r S f).card + 1)
    (pick : (∃ i ∈ trouble R r S f, ∃ w ∉ S, G.Adj i w) →
      ∃ i ∈ trouble R r S f, G.Adj i y) :
    let F:= Function.update f y z
    ∀ i ∈ insert y S, (∃ w ∉ insert y S, G.Adj i w) →
      r ≤ (R.neighborFinset (F i) \ (insert y S).image F).card +
        (paid G R r (insert y S) F).card + 1:= by
  intro F
  have fe (i) (hi : i ∈ S) : F i = f i :=
    Function.update_of_ne (show i ≠ y from fun e => hy (e ▸ hi)) _ _
  have im : (insert y S).image F = insert z (S.image f):= by
    rw [image_insert,show F y = z from Function.update_self _ _ _,image_congr fe]
  have mono : trouble R r S f ⊆ trouble R r (insert y S) F:= by
    intro x hx
    obtain ⟨xs,xb⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_insert_of_mem xs,?_⟩
    rw [fe x xs,im]
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
      (card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)))
      (mem_filter.mp xb).2⟩
  have inc (i) (hi : i ∈ trouble R r S f) (adj : G.Adj i y) :
      (paid G R r S f).card + 1 ≤ (paid G R r (insert y S) F).card:= by
    have sub : insert y (paid G R r S f) ⊆ paid G R r (insert y S) F:= by
      apply insert_subset
      · exact mem_inter.mpr ⟨mem_insert_self _ _,mem_biUnion.mpr
          ⟨i,mono hi,(G.mem_neighborFinset i y).mpr adj⟩⟩
      · exact inter_subset_inter (subset_insert _ _)
          (by intro a ha; obtain ⟨j,hj,hja⟩ := mem_biUnion.mp ha
              exact mem_biUnion.mpr ⟨j,mono hj,hja⟩)
    rw [← card_insert_of_notMem (show y ∉ paid G R r S f from fun e => hy (mem_inter.mp e).1)]
    exact card_le_card sub
  have loss (v) : (R.neighborFinset v \ S.image f).card ≤
      (R.neighborFinset v \ (insert y S).image F).card + 1:= by
    rw [im]
    apply le_trans _ (card_insert_le z _)
    apply card_le_card
    intro a ha
    simp only [mem_insert,mem_sdiff] at ha ⊢
    tauto
  intro i hi live
  rcases mem_insert.mp hi with e|hi
  · subst i
    rw [show F y = z from Function.update_self _ _ _]
    have a : r ≤ (R.neighborFinset z \ S.image f).card :=
      le_of_not_gt fun q => hz (mem_filter.mpr ⟨mem_univ _,q⟩)
    have eq : R.neighborFinset z \ insert z (S.image f) = R.neighborFinset z \ S.image f:= by
      ext v
      by_cases e : v = z
      · subst v; simp
      simp [e]
    rw [im,eq]
    omega
  · rw [fe i hi]
    obtain ⟨w,hw,iw⟩ := live
    have alive : ∃ w ∉ S, G.Adj i w:= ⟨w,fun e => hw (mem_insert_of_mem e),iw⟩
    by_cases q : f i ∈ bad R (S.image f) r
    · obtain ⟨j,hj,jy⟩ := pick ⟨i,mem_filter.mpr ⟨hi,q⟩,alive⟩
      have c:= inc j hj jy
      have s:= h i hi alive
      have v:= loss (f i)
      omega
    · have a : r ≤ (R.neighborFinset (f i) \ S.image f).card :=
        le_of_not_gt fun l => q (mem_filter.mpr ⟨mem_univ _,l⟩)
      have v:= loss (f i)
      omega
end Cap03
open Finset SimpleGraph
open scoped Classical
namespace Cap03
variable {k n : ℕ}
def Places (G : SimpleGraph (Fin k)) (R : SimpleGraph (Fin n))
    (S : Finset (Fin k)) (f : Fin k → Fin n) :=
  Set.InjOn f S ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → R.Adj (f x) (f y)
end Cap03
open SimpleGraph Finset
open scoped Classical
namespace Cap03
variable {n k : ℕ}
lemma imageDegree (G : SimpleGraph (Fin k)) (f : Fin k → Fin n)
    (inj : Function.Injective f) (v : Fin n) :
    ((G.map f).neighborFinset v).card ≤ G.maxDegree:= by
  by_cases h : ∃ x, f x = v
  · obtain ⟨x,rfl⟩ := h
    have sub : (G.map f).neighborFinset (f x) ⊆ (G.neighborFinset x).image f:= by
      intro y hy
      obtain ⟨_,a,b,ab,ea,eb⟩ := (map_adj' f G _ _).mp
        (((G.map f).mem_neighborFinset _ _).mp hy)
      rw [inj ea] at ab
      exact mem_image.mpr ⟨b,(G.mem_neighborFinset _ _).mpr ab,eb⟩
    apply (card_le_card sub).trans
    rw [card_image_of_injective _ inj,card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree _
  · have empty : (G.map f).neighborFinset v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨_,a,_,_,ea,_⟩ := (map_adj' f G _ _).mp
        (((G.map f).mem_neighborFinset _ _).mp hy)
      exact h ⟨a,ea⟩
    simp [empty]
end Cap03
open SimpleGraph Finset
open scoped Classical
namespace Cap03
end Cap03
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
abbrev E (n : ℕ):= Sym2 (Fin n)
def inc {α : Type} [DecidableEq α] (S : Finset (Sym2 α)) (i : α) :=
  (S.filter fun e => i ∈ e).card
lemma inc_graph {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (i : α) : inc G.edgeFinset i = G.degree i:= by
  rw [inc, ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
lemma inc_union {α : Type} [DecidableEq α] {S T : Finset (Sym2 α)} (h : Disjoint S T)
    (i : α) : inc (S ∪ T) i = inc S i + inc T i:= by
  rw [inc,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl
def edges (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (f : Fin k → Fin n) :=
  univ.filter fun e => e ∈ body G A f
@[simp] lemma mem_edges {G : SimpleGraph (Fin k)} {A : Finset (Fin k)} {f : Fin k → Fin n}
    {e : E n} : e ∈ edges G A f ↔ e ∈ body G A f:= by simp [edges]
abbrev vertex (i : Fin n) : Fin n ⊕ ℕ:= .inl i
def spike (i : Fin n) : Sym2 (Fin n ⊕ ℕ):= s(vertex i, Sum.inr i.val)
lemma lift_mem (i : Fin n) (e : E n) : vertex i ∈ Sym2.map vertex e ↔ i ∈ e:= by
  simp [vertex,Sym2.mem_map]
lemma spike_mem (i j : Fin n) : vertex i ∈ spike j ↔ i = j:= by
  simp [spike,vertex,Sym2.mem_iff]
lemma spike_inj : Function.Injective (@spike n):= by
  intro i j h
  exact (spike_mem i j).mp (h ▸ (spike_mem i i).mpr rfl : vertex i ∈ spike j)
lemma split_edges {G : SimpleGraph (Fin k)} {A : Finset (Fin k)} {P : Fin k → Fin k}
    {f : Fin k → Fin n} (cut : Cut G A P) (inj : Set.InjOn f (↑(univ \ A) : Set (Fin k))) :
    let B:= (edges G A f).image (Sym2.map vertex)
    let D:= (tags A P f).image spike
    (G.edgeFinset.image (Sym2.map (label A P f))) = B ∪ D ∧ Disjoint B D:= by
  dsimp only
  constructor
  · ext e
    rw [show e ∈ G.edgeFinset.image (Sym2.map (label A P f)) ↔ e ∈ (G.map (label A P f)).edgeSet by
      have h:= SimpleGraph.edgeSet_map (⟨_,(encoding cut inj).1⟩ : Fin k ↪ Fin n ⊕ ℕ) G
      change (G.map (label A P f)).edgeSet = (Sym2.map (label A P f)) '' G.edgeSet at h
      rw [h]; simp]
    simp only [(encoding cut inj).2.2.2.2,mem_union,mem_image,mem_edges]
    simp [vertex,spike,eq_comm]
  · apply Finset.disjoint_left.mpr
    rintro _ he hd
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,hj⟩ := mem_image.mp hd
    have hm : Sum.inr j.val ∈ Sym2.map vertex z:= hj ▸ (by simp [spike,Sym2.mem_iff] : Sum.inr j.val ∈ spike j)
    simp [Sym2.mem_map,vertex] at hm
def charge (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (P : Fin k → Fin k)
    (f : Fin k → Fin n) (i : Fin n):= inc (G.edgeFinset.image (Sym2.map (label A P f))) (vertex i)
lemma local_count {G : SimpleGraph (Fin k)} {A : Finset (Fin k)} {P : Fin k → Fin k}
    {f : Fin k → Fin n} (cut : Cut G A P) (inj : Set.InjOn f (↑(univ \ A) : Set (Fin k))) :
    (edges G A f).card + (tags A P f).card = G.edgeFinset.card ∧
    ∀ i, inc (edges G A f) i + (if i ∈ tags A P f then 1 else 0) = charge G A P f i:= by
  obtain ⟨eq,dis⟩ := split_edges cut inj
  have hv : Function.Injective (@vertex n):= Sum.inl_injective
  have hf:= (encoding cut inj).1
  constructor
  · have h:= card_image_of_injective G.edgeFinset (Sym2.map.injective hf)
    rw [eq,card_union_of_disjoint dis,card_image_of_injective _ (Sym2.map.injective hv),
      card_image_of_injective _ spike_inj] at h
    exact h
  · intro i
    rw [charge,eq,inc_union dis]
    simp only [inc,filter_image,lift_mem,spike_mem,card_image_of_injective _ spike_inj,
      card_image_of_injective _ (Sym2.map.injective hv)]
    by_cases hi : i ∈ tags A P f
    · rw [show ((tags A P f).filter fun x => i = x) = {i} by ext z; simp [eq_comm]; grind]
      simp [hi]
    · rw [show ((tags A P f).filter fun x => i = x) = ∅ by ext z; simp; grind]
      simp [hi]
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
lemma charge_eq (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (P : Fin k → Fin k)
    (f : Fin k → Fin n) (cut : Cut G A P) (inj : Set.InjOn f (↑(univ \ A) : Set (Fin k)))
    (i : Fin n) :
    charge G A P f i = ∑ x ∈ univ \ A, if f x = i then G.degree x else 0:= by
  let g:= label A P f
  have hg : Function.Injective g:= (encoding cut inj).1
  have test (x : Fin k) : g x = vertex i ↔ x ∉ A ∧ f x = i:= by
    by_cases h : x ∈ A <;> simp [g,label,h,vertex]
  let D:= ((univ \ A).filter fun x => f x = i)
  rw [← sum_filter]
  change inc (G.edgeFinset.image (Sym2.map g)) (vertex i) = ∑ x ∈ D, G.degree x
  rw [inc,filter_image,card_image_of_injective _ (Sym2.map.injective hg)]
  by_cases h : ∃ x, g x = vertex i
  · obtain ⟨x,hx⟩ := h
    have one : D = {x}:= by
      ext y
      simp only [D,mem_filter,mem_sdiff,mem_univ,true_and,mem_singleton,← test,← hx,hg.eq_iff]
    rw [one,sum_singleton,← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]
    congr 1
    ext e
    simp [Sym2.mem_map,← hx,hg.eq_iff]
  · have nil : D = ∅ := by
      ext y
      simp only [D,mem_filter,mem_sdiff,mem_univ,true_and,← test,notMem_empty,iff_false]
      exact fun e => h ⟨y,e⟩
    rw [nil,sum_empty,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp (mem_filter.mp he).2
    exact h ⟨x,hx⟩
variable {I : Finset ℕ}
variable {T : (k : ℕ) → SimpleGraph (Fin k)}
variable {A : (k : I) → Finset (Fin k)} {P : (k : I) → Fin k → Fin k}
variable {f : (k : I) → Fin k → Fin n} {R : SimpleGraph (Fin n)}
structure Placed (R : SimpleGraph (Fin n)) (T : (k : ℕ) → SimpleGraph (Fin k))
    (A : (k : I) → Finset (Fin k)) (P : (k : I) → Fin k → Fin k)
    (f : (k : I) → Fin k → Fin n) : Prop where
  cut : ∀ k : I, Cut (T k) (A k) (P k)
  inj : ∀ k, Set.InjOn (f k) (↑(univ \ A k) : Set (Fin k))
  sub : ∀ k : I, body (T k) (A k) (f k) ⊆ R.edgeSet
  sep : ∀ k l : I, k.val < l.val →
    Disjoint (body (T k) (A k) (f k)) (body (T l) (A l) (f l))
def residual (R : SimpleGraph (Fin n)) (T : (k : ℕ) → SimpleGraph (Fin k))
    (A : (k : I) → Finset (Fin k)) (f : (k : I) → Fin k → Fin n) :=
  R.edgeFinset \ univ.biUnion fun k : I => edges (T k) (A k) (f k)
lemma Placed.disjoint (p : Placed R T A P f) :
    (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun k : I => edges (T k) (A k) (f k)):= by
  intro k _ l _ h
  apply Finset.disjoint_left.mpr
  intro e he hf
  have a:= mem_edges.mp he
  have b:= mem_edges.mp hf
  rcases lt_or_gt_of_ne h with lt|lt
  · exact Set.disjoint_left.mp (p.sep k l lt) a b
  · exact Set.disjoint_left.mp (p.sep l k lt) b a
lemma Placed.subset (p : Placed R T A P f) :
    (univ.biUnion fun k : I => edges (T k) (A k) (f k)) ⊆ R.edgeFinset:= by
  intro e he
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
  exact mem_edgeFinset.mpr (p.sub k (mem_edges.mp hk))
lemma Placed.total (p : Placed R T A P f)
    (tree : ∀ k ∈ I, (T k).IsTree)
    (budget : ∑ k ∈ I, (k-1) = R.edgeFinset.card) :
    (residual R T A f).card = ∑ i, (members A P f i).card:= by
  have cnt : ∑ i, (members A P f i).card = ∑ k : I, (tags (A k) (P k) (f k)).card:= by
    simp only [members,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  have mass : (∑ k : I, (T k).edgeFinset.card) = R.edgeFinset.card:= by
    rw [← budget,← Finset.sum_attach I (fun k => k-1)]
    apply sum_congr (Finset.attach_eq_univ.symm)
    intro k _
    have h:= (tree k k.property).card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  simp_rw [fun k : I => (local_count (p.cut k) (p.inj k)).1.symm] at mass
  rw [sum_add_distrib] at mass
  rw [residual,card_sdiff_of_subset p.subset,card_biUnion p.disjoint,cnt]
  omega
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
lemma mixed {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : ℕ → Finset X) (B : ℕ → Finset Y) (n j a : ℕ) (x : X)
    (small : (B j).card ≤ 4000*a)
    (cross : ∀ y, 250 * ((range n).filter fun i => x ∈ A i ∧ y ∈ B i).card ≤ a) :
    ∑ i ∈ range n, (if i < j ∧ x ∈ A i then (B i ∩ B j).card else 0) ≤ a * (16*a):= by
  have one (i : ℕ) :
      (if i < j ∧ x ∈ A i then (B i ∩ B j).card else 0) ≤
      ∑ y ∈ B j, if x ∈ A i ∧ y ∈ B i then 1 else 0:= by
    split
    next h =>
      rw [← card_filter]
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨(mem_inter.mp hy).2,h.2,(mem_inter.mp hy).1⟩
    next => exact Nat.zero_le _
  apply le_trans (sum_le_sum fun i _ => one i)
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ (by decide : 0 < (250:ℕ))
  rw [mul_sum]
  calc
    _ ≤ ∑ _y ∈ B j, a:= by
      apply sum_le_sum
      intro y _
      rw [← card_filter]
      exact cross y
    _ = (B j).card*a:= by simp
    _ ≤ 4000*a*a:= Nat.mul_le_mul_right _ small
    _ = _:= by ring
lemma mixed_ext {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Fin n → Finset X) (B : Fin n → Finset Y) (x : X) (y : Y) :
    ((range n).filter fun i => x ∈ extn A i ∧ y ∈ extn B i).card =
    (univ.filter fun i => x ∈ A i ∧ y ∈ B i).card:= by
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,by simpa only [extn_val] using (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    let v:= (⟨i,mem_range.mp (mem_filter.mp hi).1⟩ : Fin n)
    refine ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [← extn_val A v,← extn_val B v]
    exact (mem_filter.mp hi).2
structure Sparse {K : Type} [DecidableEq K] (a : ℕ) (M : Fin n → Finset K)
    (W : Fin n → Finset (Fin n)) (C : K → Finset (Fin n)) : Prop where
  rows : ∀ i, ∀ k ∈ M i, 2 * ((W i ∩ C k).card + 20*a) ≤ (M i).card
  cols : ∀ i, ∀ z ∈ W i, 2 * (((M i).filter fun k => z ∈ C k).card + 20*a) ≤ (M i).card
  mass : ∀ i, 1000*a ≤ (M i).card
  upper : ∀ i, (M i).card ≤ 4000*a
  cross : ∀ k z, 250 * (univ.filter fun i => k ∈ M i ∧ z ∈ W i).card ≤ a
  hall : ∀ S : Finset (Fin n), ∑ i ∈ S, (M i).card ≤ (S.biUnion (pool W)).card
lemma finish {n d a : ℕ} {R : SimpleGraph (Fin n)} {I : Finset ℕ}
    {T : (k : ℕ) → SimpleGraph (Fin k)}
    {A : (k : I) → Finset (Fin k)} {P : (k : I) → Fin k → Fin k}
    (ha : 12 ≤ a) (large : scale d ≤ a) (hn : n ≤ scale d*a)
    (npos : 0 < n) (few : I.card ≤ n)
    (cuts : ∀ k : I, Cut (T k) (A k) (P k))
    (f : (k : I) → Fin k → Fin n) (W : Fin n → Finset (Fin n))
    (fi : ∀ k, Set.InjOn (f k) (↑(univ \ A k) : Set (Fin k)))
    (bsub : ∀ k : I, body (T k) (A k) (f k) ⊆ R.edgeSet)
    (bdisj : ∀ k l : I, k.val < l.val →
      Disjoint (body (T k) (A k) (f k)) (body (T l) (A l) (f l)))
    (ok : ∀ i, ∀ z ∈ W i, R.Adj i z ∧ ∀ k : I, s(i,z) ∉ body (T k) (A k) (f k))
    (H : Sparse a (members A P f) W (fun k => core (A k) (f k))) : Goal d n R I T:= by
  let M:= members A P f
  let C:= fun k => core (A k) (f k)
  let B:= fun k : I => body (T k) (A k) (f k)
  let g:= fun k => label (A k) (P k) (f k)
  let u:= fun i : ℕ => if h : i < n then (⟨i,h⟩ : Fin n) else ⟨0,npos⟩
  have uv (i : Fin n) : u i.val = i:= by simp [u]
  have hall:= H.hall
  obtain ⟨O,ow,card,disj⟩ := fill (fun i => (M i).card) W hall
  have enc (k : I):= encoding (cuts k) (fi k)
  have liftO (i : Fin n) (z : Fin n) (hz : z ∈ O i):= ok i z (ow i hz)
  refine ⟨extn M,extn O,C,16*a,4*a,⟨by omega,?_,?_,?_,?_⟩,?_,u,B,g,
    bsub,?_,bdisj,?_,?_,?_,?_⟩
  · intro i hi
    simpa [extn,hi] using (card ⟨i,hi⟩).symm
  · intro i hi k hk
    let j : Fin n:= ⟨i,hi⟩
    rw [show extn M i = M j from extn_val M j] at hk ⊢
    rw [show extn O i = O j from extn_val O j]
    have h : 2*((W j ∩ C k).card + 20*a) ≤ (M j).card:= H.rows j k hk
    have r : (O j ∩ C k).card ≤ (W j ∩ C k).card :=
      card_le_card (inter_subset_inter (ow j) (Subset.refl _))
    omega
  · intro i hi z hz
    let j : Fin n:= ⟨i,hi⟩
    rw [show extn O i = O j from extn_val O j] at hz
    rw [show extn M i = M j from extn_val M j]
    have h : 2*(((M j).filter fun k => z ∈ C k).card + 20*a) ≤ (M j).card :=
      H.cols j z (ow j hz)
    omega
  · have cnt:= countTests ha large hn (K:= I) (by simpa using few)
    refine budget (by omega) cnt (fun t i =>
      Sum.elim (fun k => if i < t.1.val ∧ k ∈ extn M i then
        (extn O i ∩ extn O t.1.val).card else 0)
        (fun z => if i < t.1.val ∧ z ∈ extn O i then
        (extn M i ∩ extn M t.1.val).card else 0) t.2) ?_
    rintro ⟨j,k|z⟩
    · apply mixed (extn M) (extn O) n j.val a k
      · rw [extn_val,card]
        exact H.upper j
      · intro z
        rw [mixed_ext]
        apply le_trans _ (H.cross k z)
        exact Nat.mul_le_mul_left _ (card_le_card fun i hi =>
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1,ow i (mem_filter.mp hi).2.2⟩)
    · apply mixed (extn O) (extn M) n j.val a z
      · rw [extn_val]
        exact H.upper j
      · intro k
        rw [mixed_ext]
        apply le_trans _ (H.cross k z)
        exact Nat.mul_le_mul_left _ (card_le_card fun i hi =>
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2,ow i (mem_filter.mp hi).2.1⟩)
  · intro i hi
    let j : Fin n:= ⟨i,hi⟩
    rw [show extn M i = M j from extn_val M j]
    apply hn.trans
    have h : 1000*a ≤ (M j).card:= H.mass j
    calc
      _ = 10^11*(d+1)*(1000*a):= by unfold scale; ring
      _ ≤ _:= Nat.mul_le_mul_left _ h
  · intro i hi e he
    obtain ⟨z,hz,rfl⟩ := he
    let j : Fin n:= ⟨i,hi⟩
    rw [show u i = j from uv j]
    apply (liftO j z _).1
    rwa [← extn_val O j]
  · intro i hi k
    apply Set.disjoint_left.mpr
    rintro _ h ⟨z,hz,rfl⟩
    let j : Fin n:= ⟨i,hi⟩
    rw [show u i = j from uv j] at h
    exact (liftO j z (by rwa [← extn_val O j])).2 k h
  · intro i j hij hj
    let l : Fin n:= ⟨i,hij.trans hj⟩
    let m : Fin n:= ⟨j,hj⟩
    apply Set.disjoint_left.mpr
    intro e he hf
    refine Finset.disjoint_left.mp (disj l m (ne_of_lt (show l < m from hij))) (show e ∈ pool O l from ?_) (show e ∈ pool O m from ?_)
    · obtain ⟨z,hz,rfl⟩ := he
      exact mem_image.mpr ⟨z,by rwa [← extn_val O l],by rw [show u i = l from uv l]⟩
    · obtain ⟨z,hz,rfl⟩ := hf
      exact mem_image.mpr ⟨z,by rwa [← extn_val O m],by rw [show u j = m from uv m]⟩
  · intro i hi k hk
    let j : Fin n:= ⟨i,hi⟩
    rw [show extn M i = M j from extn_val M j] at hk
    exact (enc k).2.1 j ((mem_members A P f j k).mp hk)
  · intro k
    obtain ⟨ginj,_,hc,ht,edge⟩ := enc k
    refine ⟨ginj,hc,?_,?_⟩
    · intro x i hi
      obtain ⟨j,hj,rfl⟩ := ht x i hi
      rw [extn_val]
      exact ⟨j.isLt,(mem_members A P f j k).mpr hj⟩
    · intro e
      refine (edge e).trans (or_congr Iff.rfl ?_)
      constructor
      · rintro ⟨j,hj,he⟩
        refine ⟨j.val,j.isLt,?_,?_⟩
        · rw [extn_val]; exact (mem_members A P f j k).mpr hj
        · rwa [uv]
      · rintro ⟨i,hi,hk,he⟩
        let j : Fin n:= ⟨i,hi⟩
        rw [show extn M i = M j from extn_val M j] at hk
        rw [show u i = j from uv j] at he
        exact ⟨j,(mem_members A P f j k).mp hk,he⟩
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
abbrev Rel (n : ℕ):= Fin n → Fin n → Prop
def near (F : Finset (E n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun z => s(i,z) ∈ F
def out (F : Finset (E n)) (D : Rel n) (i : Fin n) : Finset (Fin n) :=
  (near F i).filter (D i)
@[simp] lemma near_iff {i j : Fin n} {F : Finset (E n)} :
    j ∈ near F i ↔ s(i,j) ∈ F:= by simp [near]
@[simp] lemma out_iff {i j : Fin n} {F : Finset (E n)} {D : Rel n} :
    j ∈ out F D i ↔ s(i,j) ∈ F ∧ D i j:= by simp [out]
lemma near_comm {i j : Fin n} {F : Finset (E n)} :
    j ∈ near F i ↔ i ∈ near F j:= by rw [near_iff,near_iff,Sym2.eq_swap]
lemma near_card (F : Finset (E n)) (i : Fin n) :
    (near F i).card = inc F i:= by
  symm
  unfold inc
  symm
  apply card_bij (fun z _ => s(i,z))
  · intro z hz
    exact mem_filter.mpr ⟨near_iff.mp hz,by simp⟩
  · intro x _ y _ eq
    simp at eq
    grind
  · intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp h'
    exact ⟨z,near_iff.mpr h,rfl⟩
def Tournament (D : Rel n) : Prop:= ∀ i j, i ≠ j → (D i j ↔ ¬ D j i)
lemma out_sep (F : Finset (E n)) {D : Rel n} (hd : Tournament D) (i j : Fin n) (ne : i ≠ j) :
    Disjoint (pool (out F D) i) (pool (out F D) j):= by
  apply Finset.disjoint_left.mpr
  rintro e hi hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,eq⟩ := mem_image.mp hj
  have hi' : i ∈ s(j,y):= eq.symm ▸ (by simp : i ∈ s(i,x))
  have hj' : j ∈ s(i,x):= eq ▸ (by simp : j ∈ s(j,y))
  have yi:= (Sym2.mem_iff.mp hi').resolve_left ne
  have xj:= (Sym2.mem_iff.mp hj').resolve_left ne.symm
  subst y; subst x
  exact (hd i j ne).mp (out_iff.mp hx).2 (out_iff.mp hy).2
lemma out_supply (F : Finset (E n)) {D : Rel n} (hd : Tournament D)
    (nl : ∀ i, s(i,i) ∉ F) : F.card ≤ ∑ i, (out F D i).card:= by
  have sub : F ⊆ univ.biUnion (pool (out F D)):= by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro h
      have ne : i ≠ j:= by rintro rfl; exact nl _ h
      by_cases a : D i j
      · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,out_iff.mpr ⟨h,a⟩,rfl⟩⟩
      · exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨i,out_iff.mpr
          ⟨by rwa [Sym2.eq_swap],(hd j i ne.symm).mpr a⟩,Sym2.eq_swap⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
def ways (F : Finset (E n)) (D W : Rel n) (i j : Fin n) :=
  (reversible (out F D) (out F W) i).filter fun k => j ∈ reversible (out F D) (out F W) k
lemma path_count (F G : Finset (E n)) (D W : Rel n) (i j : Fin n) :
    (ways G D W i j).card ≤ (ways F D W i j).card +
      ((near G i \ near F i).card + (near G j \ near F j).card):= by
  have sub : ways G D W i j ⊆ ways F D W i j ∪ ((near G i \ near F i) ∪ (near G j \ near F j)):= by
    intro k hk
    by_cases a : s(i,k) ∈ F
    · by_cases b : s(k,j) ∈ F
      · apply mem_union_left
        simp only [ways,reversible,mem_filter,out_iff] at hk ⊢
        rw [show s(k,i) = s(i,k) from Sym2.eq_swap,show s(j,k) = s(k,j) from Sym2.eq_swap]
        exact ⟨⟨⟨a,hk.1.1.2⟩,a,hk.1.2.2⟩,⟨b,hk.2.1.2⟩,b,hk.2.2.2⟩
      · apply mem_union_right; apply mem_union_right
        simp only [ways,reversible,mem_filter,out_iff] at hk
        rw [mem_sdiff,near_iff,near_iff,show s(j,k) = s(k,j) from Sym2.eq_swap]
        exact ⟨hk.2.1.1,b⟩
    · apply mem_union_right; apply mem_union_left
      simp only [ways,reversible,mem_filter,out_iff] at hk
      exact mem_sdiff.mpr ⟨near_iff.mpr hk.1.1.1,fun h => a (near_iff.mp h)⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
lemma edit_bound {X : Type} [DecidableEq X] (L M E : Finset X)
    (h : ∀ x ∈ L, x ∉ M → x ∈ E) : L.card ≤ M.card + E.card:= by
  apply (card_le_card (show L ⊆ M ∪ E from ?_)).trans (card_union_le _ _)
  intro x hx
  exact mem_union.mpr (or_iff_not_imp_left.mpr (h x hx))
lemma out_drift (F G : Finset (E n)) (D : Rel n) (i : Fin n) :
    (out F D i).card ≤ (out G D i).card + (near F i \ near G i).card:= by
  apply edit_bound
  intro x hx no
  rw [out_iff] at hx no
  exact mem_sdiff.mpr ⟨near_iff.mpr hx.1,fun h => no ⟨near_iff.mp h,hx.2⟩⟩
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
variable {K : Type} [DecidableEq K]
structure Prepared (a : ℕ) (F G : Finset (E n)) (D W : Rel n)
    (M : Fin n → Finset K) (C : K → Finset (Fin n)) (s t : ℕ) : Prop where
  direction : Tournament D
  widen : ∀ i j, D i j → W i j
  del : ∀ i, (near G i \ near F i).card ≤ s
  add : ∀ i, (near F i \ near G i).card ≤ s
  low : ∀ i, 1000*a ≤ (M i).card
  high : ∀ i, (M i).card ≤ 4000*a
  below : ∀ i, (M i).card ≤ (out G D i).card + t
  above : ∀ i, (out G D i).card ≤ (M i).card + t
  paths : ∀ i j, i ≠ j → 2*t+4*s ≤ (ways G D W i j).card
  rows : ∀ i, ∀ k ∈ M i, 2*((out G W i ∩ C k).card+s+20*a) ≤ (M i).card
  cols : ∀ i, ∀ z ∈ near F i, 2*(((M i).filter fun k => z ∈ C k).card+20*a) ≤ (M i).card
  mixed : ∀ k z, 250*((univ.filter fun i => k ∈ M i ∧ i ∈ near G z).card+s) ≤ a
lemma Prepared.transfer {F G : Finset (E n)} {D W : Rel n}
    {M : Fin n → Finset K} {C : K → Finset (Fin n)} {a s t : ℕ}
    (q : Prepared a F G D W M C s t)
    (mass : F.card = ∑ i, (M i).card) (nl : ∀ i, s(i,i) ∉ F) :
    Sparse a M (out F W) C:= by
  refine ⟨?_,?_,q.low,q.high,?_,?_⟩
  · intro i k hk
    have b:= edit_bound (out F W i ∩ C k) (out G W i ∩ C k)
      (near F i \ near G i) (by
        intro z h hn
        obtain ⟨hz,hc⟩ := mem_inter.mp h
        obtain ⟨e,w⟩ := out_iff.mp hz
        exact mem_sdiff.mpr ⟨near_iff.mpr e,fun v =>
          hn (mem_inter.mpr ⟨out_iff.mpr ⟨near_iff.mp v,w⟩,hc⟩)⟩)
    have:= q.rows i k hk
    have:= q.add i
    omega
  · exact fun i z hz => q.cols i z (mem_filter.mp hz).1
  · intro k z
    have b:= edit_bound (univ.filter fun i => k ∈ M i ∧ z ∈ out F W i)
      (univ.filter fun i => k ∈ M i ∧ i ∈ near G z) (near F z \ near G z) (by
        intro i hi no
        obtain ⟨hm,hz⟩ := (mem_filter.mp hi).2
        exact mem_sdiff.mpr ⟨near_comm.mp (mem_filter.mp hz).1,
          fun v => no (mem_filter.mpr ⟨mem_univ _,hm,v⟩)⟩)
    have:= q.mixed k z
    have:= q.add z
    omega
  · apply sufficient (out F D) (out F W) _ (s+t)
    · intro i z hz
      exact out_iff.mpr ⟨(out_iff.mp hz).1,q.widen _ _ (out_iff.mp hz).2⟩
    · exact out_sep _ q.direction
    · rw [← mass]
      exact out_supply _ q.direction nl
    · intro i
      have:= q.below i
      have:= q.del i
      have:= out_drift G F D i
      omega
    · intro i
      have:= q.above i
      have:= q.add i
      have:= out_drift F G D i
      omega
    · intro i j ne
      change 2*(s+t) ≤ (ways F D W i j).card
      have:= q.paths i j ne
      have:= path_count F G D W i j
      have:= q.del i
      have:= q.del j
      omega
variable {I : Finset ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
variable {A : (k : I) → Finset (Fin k)} {P : (k : I) → Fin k → Fin k}
variable {f : (k : I) → Fin k → Fin n} {R : SimpleGraph (Fin n)}
lemma residual_spec {i j : Fin n} :
    s(i,j) ∈ residual R T A f ↔ R.Adj i j ∧ ∀ k : I, s(i,j) ∉ body (T k) (A k) (f k):= by
  simp [residual]
def Witness (a : ℕ) (R : SimpleGraph (Fin n)) (I : Finset ℕ)
    (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ (A : (k : I) → Finset (Fin k)) (P : (k : I) → Fin k → Fin k)
    (f : (k : I) → Fin k → Fin n) (G : Finset (E n)) (D W : Rel n) (s t : ℕ),
    Placed R T A P f ∧ Prepared a (residual R T A f) G D W
      (members A P f) (fun k => core (A k) (f k)) s t
lemma close {a d : ℕ} (ha : 12 ≤ a) (large : scale d ≤ a) (hn : n ≤ scale d*a)
    (npos : 0 < n) (few : I.card ≤ n) (tree : ∀ k ∈ I, (T k).IsTree)
    (budget : ∑ k ∈ I, (k-1) = R.edgeFinset.card)
    (w : Witness a R I T) : Goal d n R I T:= by
  obtain ⟨A,P,f,G,D,W,s,t,h,q⟩ := w
  have no (i : Fin n) : s(i,i) ∉ residual R T A f :=
    fun e => (residual_spec.mp e).1.ne rfl
  exact finish ha large hn npos few h.cut f _ h.inj h.sub h.sep
    (fun _ _ hz => residual_spec.mp (out_iff.mp hz).1) (q.transfer (h.total tree budget) no)
def CorePacking : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (R : SimpleGraph (Fin n)) (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  I ⊆ Finset.Icc ((n+3)/4) (n/2) → n/20 ≤ I.card →
  ∑ k ∈ I, (k-1) = R.edgeFinset.card →
  let p:= (R.edgeFinset.card : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(R.degree v : ℝ)-p*n| ≤ δ*n) →
  (∀ u v, u ≠ v →
    |((Finset.univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ)-p^2*n| ≤ δ*n) →
  (∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
    n/210 ≤ (Finset.univ.filter (fun v => (T k).degree v = 1)).card) →
  ∀ (a : ℕ), 12 ≤ a → scale d ≤ a → n ≤ scale d * a →
  a = n / scale d + 1 →
  Witness a R I T
theorem reduce (main : CorePacking) :
    LeafReduction.H1:= by
  intro d hd
  obtain ⟨δ,hδ,N,H⟩ := main d hd
  refine ⟨δ,hδ,N+scale d^2+400,?_⟩
  intro n hn hp R I T sub many eq p lo hi deg co trees
  obtain ⟨a,ha,large,top,num,defa⟩ := parameters (d:= d) (n:= n) (by omega)
  have few : I.card ≤ n:= by
    have bd:= card_le_card sub
    rw [Nat.card_Icc] at bd
    omega
  exact close ha large top hp few (fun k hk => (trees k hk).1) eq
    (H n (by omega) hp R I T sub many eq lo hi deg co trees a ha large top defa)
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
variable {K : Type} [DecidableEq K]
def countAt (B : K → Finset (Fin n)) (S : Finset K) (v : Fin n) :=
  (S.filter fun k => v ∈ B k).card
def avg (B : K → Finset (Fin n)) (S : Finset K) :=
  ∑ k ∈ S, ((B k).card:ℝ) / n
def ctr (B : Finset (Fin n)) (v : Fin n) : ℝ :=
  (if v ∈ B then 1 else 0) - (B.card:ℝ)/n
lemma gram_eq (pos : 0 < n) (A B : Finset (Fin n)) :
    ∑ v, ctr A v * ctr B v = ((A ∩ B).card:ℝ) - (A.card:ℝ)*B.card/n:= by
  have e : (∑ v : Fin n, (if v ∈ A then (1:ℝ) else 0) * (if v ∈ B then (1:ℝ) else 0))
      = ((A ∩ B).card:ℝ):= by
    rw [show A ∩ B = univ.filter (fun x => x ∈ A ∧ x ∈ B) by ext; simp,← sum_boole]
    apply sum_congr rfl
    intro v _
    simp [ite_and]; split_ifs <;> rfl
  have h : (n:ℝ) ≠ 0:= by positivity
  simp only [ctr,sub_mul,mul_sub,sum_sub_distrib,e,← Finset.mul_sum,← Finset.sum_mul,
    sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring
omit [DecidableEq K] in
lemma centered_count (B : K → Finset (Fin n)) (S : Finset K) (v : Fin n) :
    (countAt B S v : ℝ) - avg B S = ∑ k ∈ S, ctr (B k) v:= by
  simp only [ctr,sum_sub_distrib,sum_boole,countAt,avg]
theorem variance (B : K → Finset (Fin n)) (S : Finset K) (pos : 0 < n)
    {e : ℝ} (he : 0 ≤ e)
    (test : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ((B x ∩ B y).card : ℝ) ≤ (B x).card*(B y).card/(n:ℝ) + e) :
    ∑ v, ((countAt B S v:ℝ) - avg B S)^2 ≤
      (S.card:ℝ) * (n + S.card*e):= by
  simp_rw [centered_count,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ S, ((n:ℝ) + S.card*e):= by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ S, ((if y = x then (n:ℝ) else 0) + e):= by
          apply sum_le_sum
          intro y hy
          rw [gram_eq pos]
          by_cases h : y = x
          · subst y
            rw [if_pos rfl,inter_self]
            have b : ((B x).card:ℝ) ≤ n:= by exact_mod_cast (show (B x).card ≤ n by simpa using card_le_univ (B x))
            exact (sub_le_self _ (by positivity)).trans (b.trans (le_add_of_nonneg_right he))
          · rw [if_neg h,zero_add]
            linarith [test x hx y hy (Ne.symm h)]
        _ = _:= by simp [sum_add_distrib,hx]
    _ = _:= by simp [mul_add]
theorem rare (B : K → Finset (Fin n)) (S : Finset K) (pos : 0 < n)
    {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u)
    (test : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ((B x ∩ B y).card : ℝ) ≤ (B x).card*(B y).card/(n:ℝ) + e)
    (Z : Finset (Fin n)) (hz : ∀ v ∈ Z, avg B S + u ≤ countAt B S v) :
    (Z.card:ℝ)*u^2 ≤ (S.card:ℝ)*(n + S.card*e):= by
  calc
    _ = ∑ _v ∈ Z, u^2:= by simp
    _ ≤ ∑ v ∈ Z, ((countAt B S v:ℝ) - avg B S)^2:= by
      apply sum_le_sum
      intro v hv
      exact pow_le_pow_left₀ hu (by linarith [hz v hv]) 2
    _ ≤ _:= (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans (variance B S pos he test)
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
variable {K : Type}
def col (B : K → Finset (Fin n)) (J : Finset K) (i : Fin n) :=
  J.filter fun k => i ∈ B k
def failures (X Y : K → Finset (Fin n)) (J : Finset K) (q : ℝ) (i : Fin n) :=
  univ.filter fun z => q ≤ (countAt Y (col X J i) z : ℝ)
lemma count_swap (X Y : K → Finset (Fin n)) (J : Finset K) (i z : Fin n) :
    countAt Y (col X J i) z = countAt X (col Y J z) i:= by
  simp only [countAt,col,filter_filter]
  simp [and_comm]
def PairTest (X : K → Finset (Fin n)) (J : Finset K) (e : ℝ) :=
  ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ((X x ∩ X y).card : ℝ) ≤ (X x).card*(X y).card/(n:ℝ) + e
lemma rare_side (X Y : K → Finset (Fin n)) (J : Finset K)
    {e q u : ℝ} (pos : 0 < n) (he : 0 ≤ e) (hu : 0 ≤ u)
    (test : PairTest Y J e) (i : Fin n) (gap : avg Y (col X J i) + u ≤ q) :
    ((failures X Y J q i).card:ℝ)*u^2 ≤ (J.card:ℝ)*(n + J.card*e):= by
  classical
  let S:= col X J i
  have sub : S ⊆ J:= filter_subset _ _
  have le : (S.card:ℝ) ≤ J.card:= by exact_mod_cast card_le_card sub
  apply le_trans (rare Y S pos he hu (fun x hx y hy => test x (sub hx) y (sub hy))
    _ (fun _ h => gap.trans (mem_filter.mp h).2))
  gcongr
theorem faults (X Y : K → Finset (Fin n)) (J : Finset K)
    {e q u : ℝ} (pos : 0 < n) (he : 0 ≤ e) (hu : 0 ≤ u)
    (tx : PairTest X J e) (ty : PairTest Y J e)
    (row : ∀ i, avg Y (col X J i) + u ≤ q)
    (column : ∀ i, avg X (col Y J i) + u ≤ q) (i : Fin n) :
    ((univ.filter fun z => q ≤ (countAt Y (col X J i) z:ℝ) ∨
      q ≤ (countAt Y (col X J z) i:ℝ)).card:ℝ)*u^2 ≤
      2*((J.card:ℝ)*(n+J.card*e)):= by
  classical
  have eq : (univ.filter fun z => q ≤ (countAt Y (col X J i) z:ℝ) ∨
      q ≤ (countAt Y (col X J z) i:ℝ)) = failures X Y J q i ∪ failures Y X J q i:= by
    ext z
    simp only [failures,mem_union,mem_filter,mem_univ,true_and,count_swap X Y J z i]
  rw [eq]
  have h : ((failures X Y J q i ∪ failures Y X J q i).card:ℝ) ≤
      (failures X Y J q i).card + (failures Y X J q i).card:= by
    exact_mod_cast card_union_le _ _
  apply le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [add_mul,two_mul]
  exact add_le_add (rare_side X Y J pos he hu ty i (row i))
    (rare_side Y X J pos he hu tx i (column i))
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
set_option maxHeartbeats 650000 in
lemma extend {G : SimpleGraph (Fin k)} (R H : SimpleGraph (Fin n))
    {r b d e : ℕ} (tree : G.IsTree) (deg : G.maxDegree ≤ d)
    (big : b*d + b + e + 1 < r) (small : 2*k ≤ n)
    (loss : ∀ i, (R.neighborFinset i \ H.neighborFinset i).card ≤ e)
    (exc : ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad R U r).card ≤ b)
    (S₀ : Finset (Fin k)) (g : Fin k → Fin n) (start : S₀.Nonempty)
    (link : Linked G S₀) (valid : Places G H S₀ g)
    (mindeg : ∀ i, r + S₀.card ≤ (R.neighborFinset i).card) :
    ∃ f, Places G H univ f ∧ ∀ v ∈ S₀, f v = g v:= by
  have go (m : ℕ) (S : Finset (Fin k)) (f : Fin k → Fin n)
      (bound : k ≤ S.card + m) (ne : S.Nonempty) (lk : Linked G S)
      (ok : Places G H S f)
      (old : S₀ ⊆ S) (agree : ∀ v ∈ S₀, f v = g v)
      (pot : ∀ i ∈ S, (∃ w ∉ S, G.Adj i w) →
        r ≤ (R.neighborFinset (f i) \ S.image f).card + (paid G R r S f).card + 1) :
      ∃ f, Places G H univ f ∧ ∀ v ∈ S₀, f v = g v:= by
    induction m generalizing S f with
    | zero =>
      have eq : S = univ:= eq_of_subset_of_card_le (subset_univ _) (by simpa using bound)
      exact ⟨f,eq ▸ ok,agree⟩
    | succ m ih =>
      by_cases eq : S = univ
      · exact ⟨f,eq ▸ ok,agree⟩
      have pick : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧
          ((∃ i ∈ trouble R r S f, ∃ w ∉ S, G.Adj i w) →
            ∃ i ∈ trouble R r S f, G.Adj i y):= by
        by_cases any : ∃ i ∈ trouble R r S f, ∃ w ∉ S, G.Adj i w
        · obtain ⟨x,hx,y,hy,xy⟩ := any
          exact ⟨x,(mem_filter.mp hx).1,y,hy,xy,fun _ => ⟨x,hx,xy⟩⟩
        · obtain ⟨x,hx,y,hy,xy⟩ := frontier tree ne eq
          exact ⟨x,hx,y,hy,xy,fun p => False.elim (any p)⟩
      obtain ⟨x,hx,y,hy,xy,pick⟩ := pick
      have half : 2*(S.image f).card ≤ n:= by
        have a : S.card ≤ k:= by simpa using card_le_univ S
        exact le_trans (Nat.mul_le_mul_left _ (card_image_le.trans a)) small
      have few:= exc (S.image f) half
      have pay:= paid_bound deg few ok.1
      have good:= pot x hx ⟨y,hy,xy⟩
      let N:= R.neighborFinset (f x) \ S.image f
      let D:= (R.neighborFinset (f x) \ H.neighborFinset (f x)) ∪ bad R (S.image f) r
      have ds : D.card ≤ e+b:= (card_union_le _ _).trans (Nat.add_le_add (loss _) few)
      have large : e+b < N.card:= by unfold N; omega
      have h : ¬ N ⊆ D:= fun a => (not_le.mpr (ds.trans_lt large)) (card_le_card a)
      obtain ⟨z,hz,hz'⟩ := not_subset.mp h
      obtain ⟨adj,unused⟩ := mem_sdiff.mp hz
      have safe : z ∉ bad R (S.image f) r:= fun q => hz' (mem_union.mpr (.inr q))
      have okz : H.Adj (f x) z:= by
        rw [← H.mem_neighborFinset]
        by_contra no
        exact hz' (mem_union.mpr (.inl (mem_sdiff.mpr ⟨adj,no⟩)))
      let F:= Function.update f y z
      have fy : F y = z:= Function.update_self _ _ _
      have fe (i) (hi : i ∈ S) : F i = f i :=
        Function.update_of_ne (show i ≠ y from fun t => hy (t ▸ hi)) _ _
      refine ih (insert y S) F (by rw [card_insert_of_notMem hy]; omega)
        ⟨y,mem_insert_self _ _⟩ (link_step lk hx xy) ⟨?_,?_⟩ (old.trans (subset_insert _ _))
        (fun v hv => (fe v (old hv)).trans (agree v hv)) (credit hy safe pot pick)
      · intro i hi j hj equal
        rcases mem_insert.mp hi with a|hi' <;> rcases mem_insert.mp hj with b'|hj'
        · exact a.trans b'.symm
        · rw [a,fy,fe j hj'] at equal
          exact (unused (mem_image.mpr ⟨j,hj',equal.symm⟩)).elim
        · rw [b',fy,fe i hi'] at equal
          exact (unused (mem_image.mpr ⟨i,hi',equal⟩)).elim
        · rw [fe i hi',fe j hj'] at equal
          exact ok.1 hi' hj' equal
      · intro i hi j hj ij
        rcases mem_insert.mp hi with a|hi' <;> rcases mem_insert.mp hj with b'|hj'
        · exact (ij.ne (a.trans b'.symm)).elim
        · rw [a] at ij
          rw [a,fy,fe j hj',unique_old tree lk hx hy xy j hj' ij.symm]
          exact okz.symm
        · rw [b'] at ij
          rw [b',fy,fe i hi',unique_old tree lk hx hy xy i hi' ij]
          exact okz
        · rw [fe i hi',fe j hj']
          exact ok.2 i hi' j hj' ij
  refine go k S₀ g (by omega) start link valid (Subset.refl _) (fun _ _ => rfl) ?_
  intro i _ _
  have h : (R.neighborFinset (g i)).card ≤ (R.neighborFinset (g i) \ S₀.image g).card + (S₀.image g).card:= card_le_card_sdiff_add_card
  have h' := mindeg (g i)
  have h'' : (S₀.image g).card ≤ S₀.card:= card_image_le
  omega
lemma within {G : SimpleGraph (Fin k)} {S B : Finset (Fin k)}
    (link : Linked G B) (ne : S.Nonempty) (sub : S ⊆ B) (neq : S ≠ B) :
    ∃ x ∈ S, ∃ y ∈ B \ S, G.Adj x y:= by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ B ⊆ S from fun h => neq (Subset.antisymm sub h))
  let H : SimpleGraph (Fin k) :=
    { Adj:= fun u v => G.Adj u v ∧ u ∈ B ∧ v ∈ B
      symm:= ⟨fun _ _ a => ⟨a.1.symm,a.2.2,a.2.1⟩⟩
      loopless:= ⟨fun _ a => a.1.ne rfl⟩ }
  have reach : H.Reachable x y:= link H (fun _ hu _ hv e => ⟨e,hu,hv⟩) x (sub hx) y hy
  by_contra ho
  have shut (u v : Fin k) (e : H.Adj u v) (h : u ∈ S) : v ∈ S:= by
    by_contra hv
    exact ho ⟨u,h,v,mem_sdiff.mpr ⟨e.2.2,hv⟩,e.1⟩
  have step {u v : Fin k} (w : H.Walk u v) : u ∈ S → v ∈ S:= by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun hu => ih (shut _ _ a hu)
  exact ny (step reach.some hx)
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
lemma enlarge {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin n)}
    {U : Finset (Fin k)} {f : Fin k → Fin n}
    (ok : Places G H U f) {y : Fin k} (hy : y ∉ U) {z : Fin n} (hz : z ∉ U.image f)
    (good : ∀ x ∈ U, G.Adj x y → H.Adj (f x) z) :
    Places G H (insert y U) (Function.update f y z):= by
  let F:= Function.update f y z
  have fy : F y = z:= Function.update_self _ _ _
  have fe (i) (hi : i ∈ U) : F i = f i :=
    Function.update_of_ne (show i ≠ y from fun h => hy (h ▸ hi)) _ _
  change Places _ _ _ F
  constructor
  · intro i hi j hj eq
    rcases mem_insert.mp hi with a|hi'
    · subst i
      rcases mem_insert.mp hj with rfl|hj'
      · rfl
      rw [fy,fe j hj'] at eq
      exact (hz (mem_image.mpr ⟨j,hj',eq.symm⟩)).elim
    · rcases mem_insert.mp hj with b|hj'
      · subst j
        rw [fe i hi',fy] at eq
        exact (hz (mem_image.mpr ⟨i,hi',eq⟩)).elim
      rw [fe i hi',fe j hj'] at eq
      exact ok.1 hi' hj' eq
  · intro i hi j hj ij
    rcases mem_insert.mp hi with a|hi' <;> rcases mem_insert.mp hj with b|hj'
    · exact (ij.ne (a.trans b.symm)).elim
    · subst i; rw [fy,fe j hj']; exact (good j hj' ij.symm).symm
    · subst j; rw [fe i hi',fy]; exact good i hi' ij
    · rw [fe i hi',fe j hj']; exact ok.2 i hi' j hj' ij
set_option maxHeartbeats 650000 in
theorem seed {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin n)}
    {B L : Finset (Fin k)} {g : Fin k → Fin n}
    (tree : G.IsTree) (lk : Linked G B) (sub : L ⊆ B) (start : L.Nonempty)
    (ok : Places G H L g)
    (gap : ∀ y ∈ B \ L, ∀ v ∈ L, ∀ w ∈ L, G.Adj v y → G.Adj w y → v = w)
    (wide : ∀ u v, B.card < (H.neighborFinset u ∩ H.neighborFinset v).card) :
    ∃ f, Places G H B f ∧ ∀ v ∈ L, f v = g v:= by
  have go (m : ℕ) (S : Finset (Fin k)) (f : Fin k → Fin n)
      (bound : B.card ≤ S.card + m) (ne : S.Nonempty) (sb : S ⊆ B) (conn : Linked G S)
      (valid : Places G H (S ∪ L) f) (ag : ∀ v ∈ L, f v = g v) :
      ∃ f, Places G H B f ∧ ∀ v ∈ L, f v = g v:= by
    induction m generalizing S f with
    | zero =>
      have eq:= eq_of_subset_of_card_le sb (by omega : B.card ≤ S.card)
      rw [eq,union_eq_left.mpr sub] at valid
      exact ⟨f,valid,ag⟩
    | succ m ih =>
      by_cases eq : S = B
      · rw [eq,union_eq_left.mpr sub] at valid
        exact ⟨f,valid,ag⟩
      obtain ⟨x,hx,y,hy,xy⟩ := within lk ne sb eq
      obtain ⟨yb,ys⟩ := mem_sdiff.mp hy
      have bd : B.card ≤ (insert y S).card + m:= by rw [card_insert_of_notMem ys]; omega
      have sub' := insert_subset yb sb
      have ne' := insert_nonempty y S
      have lk' := link_step conn hx xy
      by_cases yl : y ∈ L
      · apply ih (insert y S) f bd ne' sub' lk' _ ag
        rwa [insert_union,insert_eq_of_mem (mem_union_right _ yl)]
      have pivot : ∃ v, ∀ w ∈ L, G.Adj w y → w = v:= by
        by_cases yes : ∃ w ∈ L, G.Adj w y
        · obtain ⟨v,hv,vy⟩ := yes
          exact ⟨v,fun w hw wy => gap y (mem_sdiff.mpr ⟨yb,yl⟩) w hw v hv wy vy⟩
        exact ⟨x,fun w hw wy => (yes ⟨w,hw,wy⟩).elim⟩
      obtain ⟨v,pv⟩ := pivot
      have many:= wide (f x) (f v)
      have few : ((S ∪ L).image f).card ≤ B.card :=
        card_image_le.trans (card_le_card (union_subset sb sub))
      obtain ⟨z,hz,unused⟩ := not_subset.mp (show ¬ (H.neighborFinset (f x) ∩ H.neighborFinset (f v))
        ⊆ (S ∪ L).image f from fun h => (not_le.mpr (few.trans_lt many)) (card_le_card h))
      refine ih (insert y S) (Function.update f y z) bd ne' sub' lk' ?_ ?_
      · rw [insert_union]
        refine enlarge valid (by simp [ys,yl]) unused ?_
        intro w hw wy
        rcases mem_union.mp hw with ws|wl
        · rw [unique_old tree conn hx ys xy w ws wy]
          exact (H.mem_neighborFinset _ _).mp (mem_inter.mp hz).1
        · rw [pv w wl wy]
          exact (H.mem_neighborFinset _ _).mp (mem_inter.mp hz).2
      · intro i hi
        rw [Function.update_of_ne (show i ≠ y from by rintro rfl; contradiction),ag i hi]
  obtain ⟨x,hx⟩ := start
  refine go B.card {x} g (by omega) (singleton_nonempty _) (singleton_subset_iff.mpr (sub hx)) ?_ ?_
    (fun _ _ => rfl)
  · intro H' _ i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
  · rwa [union_eq_right.mpr (singleton_subset_iff.mpr hx)]
theorem absorb {G : SimpleGraph (Fin k)} (R H : SimpleGraph (Fin n))
    {r b d e : ℕ} (tree : G.IsTree) (deg : G.maxDegree ≤ d)
    (big : b*d + b + e + 1 < r) (small : 2*k ≤ n)
    (loss : ∀ i, (R.neighborFinset i \ H.neighborFinset i).card ≤ e)
    (exc : ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad R U r).card ≤ b)
    {B L : Finset (Fin k)} {g : Fin k → Fin n}
    (lk : Linked G B) (sub : L ⊆ B) (start : L.Nonempty) (ok : Places G H L g)
    (gap : ∀ y ∈ B \ L, ∀ v ∈ L, ∀ w ∈ L, G.Adj v y → G.Adj w y → v = w)
    (wide : ∀ u v, B.card < (H.neighborFinset u ∩ H.neighborFinset v).card)
    (mindeg : ∀ i, r + B.card ≤ (R.neighborFinset i).card) :
    ∃ f, Places G H univ f ∧ ∀ v ∈ L, f v = g v:= by
  obtain ⟨f,hf,agr⟩ := seed tree lk sub start ok gap wide
  obtain ⟨h,hh,eq⟩ := extend R H tree deg big small loss exc B f (start.mono sub) lk hf mindeg
  exact ⟨h,hh,fun i hi => (eq i (sub hi)).trans (agr i hi)⟩
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
lemma keep_pairs (R H : SimpleGraph (Fin n)) {e w : ℕ}
    (loss : ∀ i, (R.neighborFinset i \ H.neighborFinset i).card ≤ e)
    (pair : ∀ u v, w+2*e < (R.neighborFinset u ∩ R.neighborFinset v).card) (u v : Fin n) :
    w < (H.neighborFinset u ∩ H.neighborFinset v).card:= by
  have cover : R.neighborFinset u ∩ R.neighborFinset v ⊆
      H.neighborFinset u ∩ H.neighborFinset v ∪
      ((R.neighborFinset u \ H.neighborFinset u) ∪ (R.neighborFinset v \ H.neighborFinset v)):= by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    tauto
  have h:= (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (loss u) (loss v))) _))
  have:= pair u v
  omega
set_option maxHeartbeats 800000 in
theorem spare (R : SimpleGraph (Fin n)) (Y : ℕ → SimpleGraph (Fin n))
    (T : (k : ℕ) → SimpleGraph (Fin k)) (I : Finset ℕ) (d b r e w : ℕ)
    (L : (k : ℕ) → Finset (Fin k)) (g₀ : (k : ℕ) → Fin k → Fin n)
    (pos : 0 < n) (quota : I.card*d ≤ e)
    (big : b*d + b + e + 1 < r)
    (mindeg : ∀ i, r+w ≤ (R.neighborFinset i).card)
    (pairwise : ∀ u v, w+2*e < (R.neighborFinset u ∩ R.neighborFinset v).card)
    (exc : ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad R U r).card ≤ b)
    (base : ∀ k ∈ I, R ≤ Y k)
    (trees : ∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧ 2*k ≤ n)
    (pre : ∀ k ∈ I, Places (T k) (Y k) (L k) (g₀ k))
    (own : ∀ k ∈ I, ∀ j ∈ I, k ≠ j → ∀ x ∈ L k, ∀ y ∈ L k, (T k).Adj x y →
      ¬ (Y j).Adj (g₀ k x) (g₀ k y))
    (initialPart : ∀ k ∈ I, (L k).Nonempty ∧ ∃ S : Finset (Fin k), S.card ≤ w ∧
      L k ⊆ S ∧ Linked (T k) S ∧ (∀ y ∈ S \ L k, ∀ v ∈ L k, ∀ z ∈ L k,
      (T k).Adj v y → (T k).Adj z y → v = z)) :
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k ∈ I, Function.Injective (f k) ∧ (T k).map (f k) ≤ Y k ∧
        ∀ v ∈ L k, f k v = g₀ k v) ∧
      ∀ k ∈ I, ∀ l ∈ I, k ≠ l →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet:= by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ _ => ⟨0,pos⟩,by simp,by simp⟩
  | @insert k I fresh ih =>
    have hk:= mem_insert_self k I
    have incI : I ⊆ insert k I:= subset_insert _ _
    have cost : I.card*d ≤ e:= (Nat.mul_le_mul_right _ (card_le_card incI)).trans quota
    have ts : ∀ l ∈ I, (T l).IsTree ∧ (T l).maxDegree ≤ d ∧ 2*l ≤ n :=
      fun l hl => trees l (incI hl)
    obtain ⟨f,ok,pair⟩ := ih cost (fun l hl => base l (incI hl)) ts
      (fun l hl => pre l (incI hl))
      (fun l hl j hj => own l (incI hl) j (incI hj)) (fun l hl => initialPart l (incI hl))
    let B:= fun l => (T l).map (f l)
    let H:= Y k \ ⨆ l ∈ I, B l
    have info (v w) : H.Adj v w ↔ (Y k).Adj v w ∧ ¬ ∃ i ∈ I, (B i).Adj v w:= by
      simp only [H,sdiff_adj,iSup_adj,exists_prop]
    let _ : DecidableRel H.Adj:= fun _ _ => Classical.propDecidable _
    have loss (v : Fin n) : (R.neighborFinset v \ H.neighborFinset v).card ≤ I.card*d:= by
      let U (l : ℕ):= (B l).neighborFinset v
      have cover : R.neighborFinset v \ H.neighborFinset v ⊆ I.biUnion U:= by
        intro w hw
        obtain ⟨a,b⟩ := mem_sdiff.mp hw
        have a' := (R.mem_neighborFinset _ _).mp a
        have no : ¬ H.Adj v w:= fun e => b ((H.mem_neighborFinset _ _).mpr e)
        have used : ∃ i ∈ I, (B i).Adj v w:= by
          by_contra z
          exact no ((info v w).mpr ⟨base k hk a',z⟩)
        obtain ⟨i,hi,ei⟩ := used
        exact mem_biUnion.mpr ⟨i,hi,((B i).mem_neighborFinset v w).mpr ei⟩
      exact (card_le_card cover).trans (card_biUnion_le_card_mul I U d fun i hi =>
        (imageDegree (T i) (f i) (ok i hi).1 v).trans (ts i hi).2.1)
    obtain ⟨tree,md,half⟩ := trees k hk
    obtain ⟨ne,S,hsize,hsub,link,gap⟩ := initialPart k hk
    have valid : Places (T k) H (L k) (g₀ k):= by
      refine ⟨(pre k hk).1,?_⟩
      intro x hx y hy xy
      refine (info _ _).mpr ⟨(pre k hk).2 x hx y hy xy,?_⟩
      rintro ⟨j,hj,adj⟩
      exact own k hk j (incI hj) (by rintro rfl; contradiction) x hx y hy xy ((ok j hj).2.1 adj)
    have lost : ∀ i, (R.neighborFinset i \ H.neighborFinset i).card ≤ e :=
      fun i => (loss i).trans cost
    obtain ⟨g,⟨gi,ge⟩,agr⟩ := absorb R H tree md big half lost exc link hsub ne valid gap
      (fun u v => hsize.trans_lt (keep_pairs R H lost pairwise u v))
      (fun i => le_trans (Nat.add_le_add_left hsize r) (mindeg i))
    have gH : (T k).map g ≤ H:= by
      intro v w vw
      obtain ⟨_,x,y,xy,rfl,rfl⟩ := (map_adj' g _ _ _).mp vw
      exact ge _ (mem_univ _) _ (mem_univ _) xy
    have gR : (T k).map g ≤ Y k:= fun {v w} z => ((info v w).mp (gH z)).1
    have gd (j : ℕ) (hj : j ∈ I) : Disjoint ((T k).map g).edgeSet (B j).edgeSet:= by
      apply Set.disjoint_left.mpr
      intro a
      induction a using Sym2.inductionOn with
      | _ v w =>
        intro h₁ h₂
        exact ((info v w).mp (gH h₁)).2 ⟨j,hj,h₂⟩
    let F:= Function.update f k g
    have fk : F k = g:= Function.update_self _ _ _
    have fi (j) (hj : j ∈ I) : F j = f j :=
      Function.update_of_ne (show j ≠ k from fun a => fresh (a ▸ hj)) _ _
    refine ⟨F,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with e|h
      · subst j; rw [fk]
        exact ⟨fun x y eq => gi (mem_univ x) (mem_univ y) eq,gR,agr⟩
      · rw [fi j h]; exact ok j h
    · intro i hi j hj ne
      rcases mem_insert.mp hi with e|hi' <;> rcases mem_insert.mp hj with e'|hj'
      · exact (ne (e.trans e'.symm)).elim
      · subst i; rw [fk,fi j hj']; exact gd j hj'
      · subst j; rw [fk,fi i hi']; exact (gd i hi').symm
      · rw [fi i hi',fi j hj']; exact pair i hi' j hj' ne
end Cap04
end
open Finset SimpleGraph Cap03
open scoped Classical
noncomputable section
namespace Cap04
variable {n k : ℕ}
lemma bounded_bad (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (pos : 0 < n) {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u) (r : ℕ)
    (test : PairTest (fun i => G.neighborFinset i) univ e)
    (slack : ∀ i, avg (fun i => G.neighborFinset i) U + u + r ≤ (G.degree i:ℝ)) :
    ((bad G U r).card:ℝ)*u^2 ≤ (U.card:ℝ)*(n+U.card*e):= by
  refine rare (fun i => G.neighborFinset i) U pos he hu
    (fun x _ y _ => test x (mem_univ _) y (mem_univ _)) _ ?_
  intro i hi
  have h:= (mem_filter.mp hi).2
  have eq : countAt (fun i => G.neighborFinset i) U i = (G.neighborFinset i ∩ U).card:= by
    unfold countAt
    congr 1
    ext j
    simp [and_comm,adj_comm]
  have sum:= card_inter_add_card_sdiff (G.neighborFinset i) U
  rw [card_neighborFinset_eq_degree] at sum
  rw [eq]
  have le : (G.degree i : ℝ) ≤ (G.neighborFinset i ∩ U).card + (r:ℝ):= by
    exact_mod_cast (show G.degree i ≤ (G.neighborFinset i ∩ U).card + r by omega)
  linarith [slack i]
variable {I : Finset ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
variable {A : (k : I) → Finset (Fin k)} {P : (k : I) → Fin k → Fin k}
variable {f : (k : I) → Fin k → Fin n} {R : SimpleGraph (Fin n)}
end Cap04
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
theorem trimmed (G H : SimpleGraph (Fin n)) (b r w e : ℕ)
    (loss : ∀ i, (G.neighborFinset i \ H.neighborFinset i).card ≤ b)
    (deg : ∀ i, r+b+w ≤ (G.neighborFinset i).card)
    (co : ∀ i j, i ≠ j →
      w+2*e+2*b < (G.neighborFinset i ∩ G.neighborFinset j).card)
    (room : 2*e < r)
    (exc : ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad G U (r+b)).card ≤ b) :
    (∀ i, r+w ≤ (H.neighborFinset i).card) ∧
    (∀ i j, w+2*e < (H.neighborFinset i ∩ H.neighborFinset j).card) ∧
    ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad H U r).card ≤ b:= by
  have small (i : Fin n) (U : Finset (Fin n)) :
      (G.neighborFinset i \ U).card ≤ (H.neighborFinset i \ U).card+b:= by
    refine (edit_bound _ _ (G.neighborFinset i \ H.neighborFinset i) ?_).trans
      (Nat.add_le_add_left (loss i) _)
    intro x hx no
    obtain ⟨a,c⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨a,fun h => no (mem_sdiff.mpr ⟨h,c⟩)⟩
  have dn (i : Fin n) : r+w ≤ (H.neighborFinset i).card:= by
    have h:= small i ∅
    simp only [sdiff_empty] at h
    have:= deg i
    omega
  refine ⟨dn,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [inter_self]
      have:= dn i
      omega
    let A:= G.neighborFinset i \ H.neighborFinset i
    let B:= G.neighborFinset j \ H.neighborFinset j
    have h : (G.neighborFinset i ∩ G.neighborFinset j).card ≤
        (H.neighborFinset i ∩ H.neighborFinset j).card + (A ∪ B).card:= by
      apply edit_bound
      intro x hx no
      simp only [A,B,mem_union,mem_sdiff,mem_inter] at *
      tauto
    have l : (A ∪ B).card ≤ b+b :=
      (card_union_le _ _).trans (Nat.add_le_add (loss i) (loss j))
    have:= co i j hij
    omega
  · intro U hU
    refine (card_le_card ?_).trans (exc U hU)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by have:= small i U; omega⟩
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {K : Type}
lemma avgBound (Y : K → Finset (Fin n)) (S : Finset K) (p : ℝ)
    (hn : 0 < n) (bound : ∀ k ∈ S, ((Y k).card:ℝ) ≤ p*n) :
    avg Y S ≤ S.card * p:= by
  unfold avg
  apply le_trans (b:= ∑ _k ∈ S, p)
  · exact sum_le_sum fun k hk => (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (bound k hk)
  simp
theorem sparseFaults (X C : K → Finset (Fin n)) (J : Finset K) (a b : ℕ)
    {e : ℝ} (hn : 0 < n) (ha : 0 < a) (he : 0 ≤ e)
    (tx : PairTest X J e) (tc : PairTest C J e)
    (xc : ∀ k ∈ J, (X k).card ≤ 100000*a)
    (cc : ∀ k ∈ J, 1000*(C k).card ≤ 485*n)
    (mass : ∀ i, (col X J i).card ≤ 3130*a)
    (occ : ∀ i, 100000*(col C J i).card ≤ 1520*n)
    (margin : 2*((J.card:ℝ)*(n+J.card*e)) ≤ b*(a:ℝ)^2) (i : Fin n) :
    (univ.filter fun z => 1530*a ≤ countAt C (col X J i) z ∨
      1530*a ≤ countAt C (col X J z) i).card ≤ b:= by
  have row (v : Fin n) : avg C (col X J v) + (a:ℝ) ≤ 1530*a:= by
    have h:= avgBound C (col X J v) (485/1000) hn (by
      intro k hk
      have z : (1000:ℝ)*(C k).card ≤ 485*n:= by
        exact_mod_cast cc k (mem_filter.mp hk).1
      linarith)
    have z : ((col X J v).card:ℝ) ≤ 3130*a:= by exact_mod_cast mass v
    linarith
  have column (v : Fin n) : avg X (col C J v) + (a:ℝ) ≤ 1530*a:= by
    have h:= avgBound X (col C J v) (100000*a/n) hn (by
      intro k hk
      rw [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
      exact_mod_cast xc k (mem_filter.mp hk).1)
    have z : (100000:ℝ)*(col C J v).card ≤ 1520*n:= by exact_mod_cast occ v
    have le : ((col C J v).card:ℝ)*(100000*a/n) ≤ 1520*a:= by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < n)]
      nlinarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:= ℝ) a)]
    linarith
  have h:= (faults X C J hn he (by positivity : (0:ℝ) ≤ a) tx tc row column i).trans margin
  have h' := le_of_mul_le_mul_right h (by positivity : (0:ℝ) < (a:ℝ)^2)
  have eq (m : ℕ) : (1530:ℝ)*a ≤ m ↔ 1530*a ≤ m:= by norm_cast
  simp only [eq] at h'
  exact_mod_cast h'
theorem demand {m a s t D : ℕ} {x n₀ α lam : ℝ}
    (err : |(m:ℝ)-3125*x*n₀| ≤ α*n₀+3125+100000*a/n₀)
    (orient : |(D:ℝ)-3125*x*n₀| ≤ lam*n₀)
    (scaleErr : |(a:ℝ)-x*n₀| ≤ 1)
    (fine : α*n₀+3125+100000*a/n₀+lam*n₀ ≤ t)
    (coarse : α*n₀+3125+100000*a/n₀+3125 ≤ 5*a)
    (edits : 1000*s ≤ a) :
    3120*a ≤ m ∧ m ≤ 3130*a ∧ m ≤ D+t ∧ D ≤ m+t ∧ s ≤ a:= by
  rw [abs_le] at err orient scaleErr
  refine ⟨?_,?_,?_,?_,by omega⟩
  · exact_mod_cast (show (3120:ℝ)*a ≤ m by linarith)
  · exact_mod_cast (show (m:ℝ) ≤ 3130*a by linarith)
  · exact_mod_cast (show (m:ℝ) ≤ D+(t:ℝ) by linarith)
  · exact_mod_cast (show (D:ℝ) ≤ m+(t:ℝ) by linarith)
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
theorem testers {a j m z : ℕ} (hn : (0:ℝ) < n)
    (hj : j = n / 32) {err x : ℝ}
    (ha : x*n ≤ a) (ha' : (a:ℝ) ≤ x*n+1)
    (he : 100000*err ≤ n)
    (hm : |(m:ℝ) - 100000*a*j/n| ≤ err)
    (hz : (z:ℝ) ≤ j*(485/1000:ℝ) + err) :
    |(m:ℝ)-3125*x*n| ≤ err + 3125 + 100000*a/n ∧ 100000*z ≤ 1520*n:= by
  have up : (32:ℝ)*j ≤ n:= by exact_mod_cast (show 32*j ≤ n by omega)
  have dn : (n:ℝ) ≤ 32*(j+1:ℝ):= by exact_mod_cast (show n ≤ 32*(j+1) by omega)
  have ha0 : (0:ℝ) ≤ a:= by positivity
  have frac : 0 ≤ 100000*(a:ℝ)/n:= by positivity
  rw [abs_le] at hm
  simp only [abs_le]
  have lu : 100000*(a:ℝ)*j/n ≤ 3125*a:= by
    rw [div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left up ha0]
  have ld : 3125*(a:ℝ) ≤ 100000*a*j/n + 100000*a/n:= by
    rw [← add_div,le_div_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left dn ha0]
  exact ⟨⟨by linarith,by linarith⟩,by exact_mod_cast (show (100000:ℝ)*z ≤ 1520*n by linarith)⟩
theorem intersections {a row mixed : ℕ} {w y g tagsN err : ℝ}
    (hn : (0:ℝ) < n) (hw : w ≤ 3130*a) (hy : 1000*y ≤ 485*n)
    (hg : 200000000*g ≤ n) (ht : tagsN ≤ 100000*a)
    (wy : 0 ≤ y) (wt : 0 ≤ tagsN) (he : 2000*err ≤ a)
    (hr : (row:ℝ) ≤ w*y/n+err) (hm : (mixed:ℝ) ≤ g*tagsN/n+err) :
    row ≤ 1520*a ∧ 1000*mixed ≤ a:= by
  have hr' : w*y/n ≤ 1519*a:= by
    rw [div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_right hw wy,
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:= ℝ) a)]
  have hm' : g*tagsN/n ≤ a/2000:= by
    rw [div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_right hg wt, mul_le_mul_of_nonneg_right ht hn.le]
  constructor
  · exact_mod_cast (show (row:ℝ) ≤ 1520*a by linarith)
  · exact_mod_cast (show (1000:ℝ)*mixed ≤ a by linarith)
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {A K : Type} [DecidableEq A] [DecidableEq K]
theorem assign (E : Finset A) (L : Finset K) (inc : A → A → Prop)
    (sym : ∀ x y, inc x y → inc y x) (B c : ℕ) (hc : 0 < c)
    (conf : ∀ x ∈ E, (E.filter (inc x)).card ≤ B)
    (room : B + E.card / c < L.card) :
    ∃ f : A → K, (∀ x ∈ E, f x ∈ L) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → inc x y → f x ≠ f y) ∧
      ∀ k, (E.filter fun x => f x = k).card ≤ c:= by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨k,_⟩ := card_pos.mp (show 0 < L.card by exact lt_of_le_of_lt (Nat.zero_le _) room)
    exact ⟨fun _ => k,by simp,by simp,by simp⟩
  | @insert x S fresh ih =>
    have sub : S ⊆ insert x S:= subset_insert _ _
    have len:= Nat.div_le_div_right (card_le_card sub) (c:= c)
    obtain ⟨f,inside,proper,cap⟩ := ih
      (fun y hy => (card_le_card (filter_subset_filter _ sub)).trans (conf y (sub hy)))
      (by omega)
    let bucket:= fun k => S.filter fun y => f y = k
    let full:= L.filter fun k => c ≤ (bucket k).card
    have bound : full.card ≤ S.card / c:= by
      apply (Nat.le_div_iff_mul_le hc).mpr
      have dis : (↑full : Set K).PairwiseDisjoint bucket:= by
        intro i _ j _ ne
        apply Finset.disjoint_left.mpr
        intro y a b
        exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
      calc
        _ = ∑ _i ∈ full, c:= by simp
        _ ≤ ∑ i ∈ full, (bucket i).card:= sum_le_sum fun i hi => (mem_filter.mp hi).2
        _ = (full.biUnion bucket).card:= (card_biUnion dis).symm
        _ ≤ _:= card_le_card (by
          intro y hy
          obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
          exact (mem_filter.mp h).1)
    let used:= ((insert x S).filter (inc x)).image f
    have ub : used.card ≤ B:= card_image_le.trans (conf x (mem_insert_self _ _))
    obtain ⟨k,hk,ok⟩ := exists_mem_notMem_of_card_lt_card
      (show (used ∪ full).card < L.card by have:= card_union_le used full; omega)
    have clean (y : A) (hy : y ∈ S) (bad : inc x y) : f y ≠ k:= by
      intro eq
      exact ok (mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨sub hy,bad⟩,eq⟩))
    let g:= fun y => if y = x then k else f y
    have same (y : A) (hy : y ∈ S) : g y = f y :=
      if_neg (by rintro rfl; contradiction)
    have gx : g x = k:= if_pos rfl
    refine ⟨g,?_,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|z
      · rwa [gx]
      · rw [same _ z]
        exact inside _ z
    · intro y hy z hz ne adj
      rcases mem_insert.mp hy with rfl|p <;> rcases mem_insert.mp hz with rfl|q
      · exact (ne rfl).elim
      · rw [gx,same _ q]
        exact (clean _ q adj).symm
      · rw [same _ p,gx]
        exact clean _ p (sym _ _ adj)
      · rw [same _ p,same _ q]
        exact proper _ p _ q ne adj
    · intro i
      have eq : (S.filter fun y => g y = i) = bucket i :=
        filter_congr fun y hy => by rw [same _ hy]
      rw [filter_insert,eq,gx]
      split
      · rename_i h
        subst i
        have lt : (bucket k).card < c:= lt_of_not_ge fun h =>
          ok (mem_union_right _ (mem_filter.mpr ⟨hk,h⟩))
        exact (card_insert_le _ _).trans lt
      · exact cap i
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
def incident (x y : E n) : Prop:= ∃ v, v ∈ x ∧ v ∈ y
lemma incidentBound (B : Finset (E n)) (b : ℕ) (deg : ∀ i, (near B i).card ≤ b)
    (x : E n) : (B.filter (incident x)).card ≤ 2*b:= by
  induction x using Sym2.inductionOn with
  | _ i j =>
    have sub : B.filter (incident s(i,j)) ⊆
        (B.filter fun e => i ∈ e) ∪ (B.filter fun e => j ∈ e):= by
      intro y hy
      obtain ⟨memY,v,hv,hit⟩ := mem_filter.mp hy
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨memY,hit⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨memY,hit⟩)
    rw [two_mul]
    apply (card_le_card sub).trans
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (near_card B i).symm.le.trans (deg i)
    · exact (near_card B j).symm.le.trans (deg j)
theorem matchings (B : Finset (E n)) (L : Finset ℕ) (b c : ℕ)
    (deg : ∀ i, (near B i).card ≤ b) (hc : 0 < c) (space : 2*b+B.card/c < L.card) :
    ∃ Y : ℕ → Finset (E n), L.biUnion Y = B ∧
      (↑L : Set ℕ).PairwiseDisjoint Y ∧ (∀ k, (Y k).card ≤ c) ∧
      ∀ k, ∀ x ∈ Y k, ∀ y ∈ Y k, incident x y → x = y:= by
  have sym (x y : E n) (h : incident x y) : incident y x:= by
    obtain ⟨v,a,d⟩ := h
    exact ⟨v,d,a⟩
  obtain ⟨f,inside,proper,small⟩ :=
    assign B L incident sym _ c hc (fun x _ => incidentBound B b deg x) space
  refine ⟨fun k => B.filter fun x => f x = k,?_,?_,small,?_⟩
  · ext x
    simp only [mem_biUnion,mem_filter]
    exact ⟨fun ⟨_,_,h,_⟩ => h,fun h => ⟨f x,inside x h,h,rfl⟩⟩
  · intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun _ a d =>
      ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp d).2))
  · intro k x hx y hy adj
    obtain ⟨a,z⟩ := mem_filter.mp hx
    obtain ⟨d,q⟩ := mem_filter.mp hy
    exact Classical.byContradiction fun ne => proper x a y d ne adj (z.trans q.symm)
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {I : Finset ℕ} {R : SimpleGraph (Fin n)}
    {T : (k : ℕ) → SimpleGraph (Fin k)}
    {A : (k : I) → Finset (Fin k)} {P : (k : I) → Fin k → Fin k}
    {f : (k : I) → Fin k → Fin n}
lemma members_col (J : Finset I) (outside : ∀ k ∉ J, A k = ∅) (i : Fin n) :
    members A P f i = col (fun k => tags (A k) (P k) (f k)) J i:= by
  ext k
  by_cases hk : k ∈ J
  · simp [members,col,hk]
  · simp [members,col,hk,outside k hk,tags]
theorem makeWitness (a s t : ℕ) (pl : Placed R T A P f)
    (G Q U : Finset (E n)) (D W : Cap04.Rel n)
    (dir : Tournament D) (wide : ∀ i j, D i j → W i j)
    (rem : ∀ i, (near U i).card ≤ s)
    (add : ∀ i, (near Q i).card ≤ s)
    (post : residual R T A f = (G ∪ Q) \ U)
    (tiny : 1000*s ≤ a)
    (lo : ∀ i, 3120*a ≤ (members A P f i).card)
    (hi : ∀ i, (members A P f i).card ≤ 3130*a)
    (down : ∀ i, (members A P f i).card ≤ (out G D i).card+t)
    (up : ∀ i, (out G D i).card ≤ (members A P f i).card+t)
    (waysOK : ∀ i j, i ≠ j → 2*t+4*s ≤ (ways G D W i j).card)
    (row : ∀ i, ∀ k ∈ members A P f i, (out G W i ∩ core (A k) (f k)).card ≤ 1520*a)
    (covered : ∀ i z, s(i,z) ∈ G ∪ Q →
      1530*a ≤ countAt (fun k => core (A k) (f k)) (members A P f i) z → s(i,z) ∈ U)
    (cross : ∀ k z, 1000*(tags (A k) (P k) (f k) ∩ near G z).card ≤ a) :
    Witness a R I T:= by
  refine ⟨A,P,f,G,D,W,s,t,pl,dir,wide,?_,?_,?_,?_,down,up,waysOK,?_,?_,?_⟩
  · intro i
    refine (card_le_card ?_).trans (rem i)
    intro z hz
    simp only [post,mem_sdiff,near_iff,mem_union] at hz ⊢
    tauto
  · intro i
    refine (card_le_card ?_).trans (add i)
    intro z hz
    simp only [post,mem_sdiff,near_iff,mem_union] at hz ⊢
    tauto
  · intro i
    have:= lo i
    omega
  · intro i
    have:= hi i
    omega
  · intro i k hk
    have:= row i k hk
    have:= lo i
    omega
  · intro i z hz
    rw [near_iff,post,mem_sdiff] at hz
    have c:= lt_of_not_ge (fun h => hz.2 (covered i z hz.1 h))
    simp only [countAt] at c
    have:= lo i
    omega
  · intro k z
    have eq : (univ.filter fun i => k ∈ members A P f i ∧ i ∈ near G z) =
        tags (A k) (P k) (f k) ∩ near G z:= by
      ext i
      simp [members]
    rw [eq]
    have:= cross k z
    omega
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
def potential (s : ℝ) (m : ℕ):= (s^2 + 12*(m:ℝ))^3
def slope (s : ℝ) (m : ℕ):= 6*(s^2 + 12*(m:ℝ))^2*s
lemma sixthStep (s x : ℝ) (m : ℕ) (hx : x^2 ≤ 1) :
    potential (s+x) m ≤ potential s (m+1) + slope s m * x:= by
  let u:= s^2 + 12*(m:ℝ)
  let v:= 2*s*x + x^2
  have hu : 0 ≤ u:= by unfold u; positivity
  have hs : s^2 ≤ u:= by unfold u; linarith [Nat.cast_nonneg (α:= ℝ) m]
  have hv : v ≤ u + 2:= by unfold v; nlinarith [sq_nonneg (s-x)]
  have h2 : v^2 ≤ 8*u + 2:= by
    unfold v
    nlinarith [sq_nonneg (2*s*x-x^2), mul_le_mul_of_nonneg_left hx (sq_nonneg s),
      mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  have h3 : v^2*(3*u+v) ≤ (8*u+2)*(4*u+2) :=
    (mul_le_mul_of_nonneg_left (by linarith : 3*u+v ≤ 4*u+2) (sq_nonneg v)).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  have h4:= mul_le_mul_of_nonneg_left hx (sq_nonneg u)
  have h5 : (u+v)^3 ≤ (u+12)^3 + 6*u^2*s*x:= by
    have eq : (u+v)^3 = u^3+6*u^2*s*x+3*u^2*x^2+v^2*(3*u+v):= by unfold v; ring
    rw [eq]
    nlinarith [sq_nonneg u]
  unfold potential slope
  push_cast
  convert h5 using 1 <;> simp only [u,v] <;> ring
variable {A K : Type} [Fintype A] [Fintype K]
theorem chooseStep (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (s : K → ℝ) (m : K → ℕ) (x : K → A → ℝ) (bound : ∀ k i, (x k i)^2 ≤ 1)
    (zero : ∀ k, ∑ i, p i * x k i = 0)
    (idle : ∀ k, m k = 0 → ∀ i, x k i = 0) :
    ∃ i, (∑ k, potential (s k+x k i) (m k - 1)) ≤
      ∑ k, potential (s k) (m k):= by
  let d:= fun k => slope (s k) (m k - 1)
  let cost:= fun i => ∑ k, d k * x k i
  have h : ∑ i, p i * cost i = 0:= by
    simp only [cost,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [mul_left_comm (p _) (d k)]
    rw [← mul_sum,zero,mul_zero]
  have good : ∃ i, cost i ≤ 0:= by
    by_contra! bad
    have ex : ∃ j, 0 < p j:= by
      by_contra! nn
      have zz:= sum_nonpos (s:= univ) (fun j _ => nn j)
      linarith
    obtain ⟨j,hj⟩ := ex
    exact (ne_of_gt (sum_pos' (fun i _ => mul_nonneg (hp i) (bad i).le)
      ⟨j,mem_univ _,mul_pos hj (bad j)⟩)) h
  obtain ⟨i,hi⟩ := good
  refine ⟨i,?_⟩
  calc
    _ ≤ ∑ k, (potential (s k) (m k) + d k * x k i):= by
      apply sum_le_sum
      intro k _
      by_cases z : m k = 0
      · simp [idle k z,z]
      · have step:= sixthStep (s k) (x k i) (m k-1) (bound k i)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m k)] at step
        exact step
    _ ≤ _:= by rw [sum_add_distrib]; exact add_le_of_nonpos_right hi
theorem simultaneous {State : Type} (N : ℕ) (valid : ℕ → State → Prop)
    (val : State → K → ℝ) (rem : State → K → ℕ)
    (start : State) (hs : valid 0 start) (initial : ∀ k, val start k = 0)
    (size : ∀ k, rem start k ≤ 2*n)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (step : ∀ j < N, ∀ z, valid j z → ∃ next : A → State,
      (∀ i, valid (j+1) (next i)) ∧
      (∀ k i, (val (next i) k - val z k)^2 ≤ 1) ∧
      (∀ k, ∑ i, p i * (val (next i) k - val z k) = 0) ∧
      ∀ k, (∀ i, val (next i) k = val z k ∧ rem (next i) k = rem z k) ∨
        ∀ i, rem (next i) k + 1 = rem z k)
    (u : ℝ) (big : (Fintype.card K:ℝ)*(24*(n:ℝ))^3 < u^6) (hu : 0 ≤ u) :
    ∃ z, valid N z ∧ ∀ k, |val z k| < u:= by
  let Φ:= fun z => ∑ k, potential (val z k) (rem z k)
  have iter (j : ℕ) (hj : j ≤ N) : ∃ z, valid j z ∧ Φ z < u^6:= by
    induction j with
    | zero =>
      refine ⟨start,hs,lt_of_le_of_lt ?_ big⟩
      calc
        _ ≤ ∑ _k : K, (24*(n:ℝ))^3:= by
          apply sum_le_sum
          intro k _
          simp only [potential,initial,zero_pow (by decide : 2 ≠ 0),zero_add]
          have hh : (rem start k:ℝ) ≤ 2*n:= by exact_mod_cast size k
          gcongr 1
          linarith
        _ = _:= by simp
    | succ j ih =>
      obtain ⟨z,hz,low⟩ := ih (by omega)
      obtain ⟨next,ok,bnd,mean,change⟩ := step j hj z hz
      let x:= fun k i => val (next i) k - val z k
      let m:= fun k => if (∀ i, val (next i) k = val z k ∧ rem (next i) k = rem z k)
        then 0 else rem z k
      have idle (k : K) (h : m k = 0) (i : A) : x k i = 0:= by
        rcases change k with h'|h'
        · exact sub_eq_zero.mpr (h' i).1
        · unfold m at h
          split at h
          · rename_i eq
            exact sub_eq_zero.mpr (eq i).1
          · have:= h' i
            omega
      obtain ⟨i,hi⟩ := chooseStep p hp tot (val z) m x bnd mean idle
      refine ⟨next i,ok i,lt_of_le_of_lt ?_ low⟩
      have eq (k : K) :
          potential (val (next i) k) (rem (next i) k) - potential (val z k) (rem z k) =
          potential (val z k+x k i) (m k-1) - potential (val z k) (m k):= by
        simp only [x,add_sub_cancel]
        unfold m
        split
        · rename_i h
          rw [(h i).1,(h i).2]
          simp
        · rename_i h
          have:= change k |>.resolve_left h
          rw [show rem z k - 1 = rem (next i) k by have:= this i; omega]
      apply sub_nonpos.mp
      unfold Φ
      rw [← sum_sub_distrib]
      simp_rw [eq]
      rw [sum_sub_distrib]
      exact sub_nonpos.mpr hi
  obtain ⟨z,hz,low⟩ := iter N le_rfl
  refine ⟨z,hz,fun k => ?_⟩
  have sm : potential (val z k) (rem z k) ≤ Φ z :=
    single_le_sum (f:= fun i => potential (val z i) (rem z i))
      (fun i _ => by unfold potential; positivity) (mem_univ k)
  by_contra! h
  have high : u^6 ≤ potential (val z k) (rem z k):= by
    calc
      _ = (u^2)^3:= by ring
      _ ≤ ((|val z k|)^2)^3:= by gcongr
      _ ≤ _:= by
        rw [sq_abs]
        unfold potential
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  exact (not_lt_of_ge (high.trans sm)) low
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
theorem grow (T : SimpleGraph (Fin n)) (tree : T.IsTree) (m : ℕ) (room : m < n) :
    ∃ (S : Finset (Fin n)) (F : Finset (E n)), S.card = m+1 ∧ Linked T S ∧
      F.card = m ∧ F ⊆ T.edgeFinset ∧ ∀ e ∈ F, ∀ v ∈ e, v ∈ S:= by
  induction m with
  | zero =>
    let v : Fin n:= ⟨0,room⟩
    refine ⟨{v},∅,by simp,?_,by simp,empty_subset _,by simp⟩
    intro H _ x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
  | succ m ih =>
    obtain ⟨S,F,len,lk,count,sub,adm⟩ := ih (by omega)
    have miss : S ≠ univ:= by
      intro eq
      rw [eq,card_univ,Fintype.card_fin] at len
      omega
    obtain ⟨x,hx,y,hy,xy⟩ := frontier tree (card_pos.mp (by omega)) miss
    have fresh : s(x,y) ∉ F:= fun h => hy (adm _ h _ (by simp))
    refine ⟨insert y S,insert s(x,y) F,by rw [card_insert_of_notMem hy,len],
      link_step lk hx xy,by rw [card_insert_of_notMem fresh,count],?_,?_⟩
    · exact insert_subset (by simpa using xy) sub
    · intro e he v hv
      rcases mem_insert.mp he with rfl|h
      · rcases Sym2.mem_iff.mp hv with rfl|rfl
        · exact mem_insert_of_mem hx
        · exact mem_insert_self _ _
      · exact mem_insert_of_mem (adm e h v hv)
def clash (T : SimpleGraph (Fin n)) (e f : E n) : Prop :=
  ∃ i ∈ e, ∃ j ∈ f, i = j ∨ T.Adj i j ∨ ∃ z, T.Adj i z ∧ T.Adj j z
lemma clashSym {T : SimpleGraph (Fin n)} {e f : E n} (h : clash T e f) : clash T f e:= by
  obtain ⟨i,hi,j,hj,u⟩ := h
  refine ⟨j,hj,i,hi,?_⟩
  rcases u with a|a|⟨z,p,q⟩
  · exact Or.inl a.symm
  · exact Or.inr (Or.inl a.symm)
  · exact Or.inr (Or.inr ⟨z,q,p⟩)
lemma clashBound (T : SimpleGraph (Fin n)) (d : ℕ) (hd : 3 ≤ d) (deg : T.maxDegree ≤ d)
    (F : Finset (E n)) (sub : F ⊆ T.edgeFinset) (e : E n) :
    (F.filter (clash T e)).card ≤ 4*d^3:= by
  let N:= fun v => T.neighborFinset v
  let ball:= fun v => insert v (N v ∪ (N v).biUnion N)
  have dd (v) : (N v).card ≤ d:= (card_neighborFinset_eq_degree T v).le.trans
    ((T.degree_le_maxDegree v).trans deg)
  have size (v) : (ball v).card ≤ 2*d^2:= by
    have sq:= (card_biUnion_le_card_mul (N v) N d (fun i _ => dd i)).trans
      (Nat.mul_le_mul_right _ (dd v))
    have h:= (card_union_le (N v) ((N v).biUnion N)).trans (Nat.add_le_add (dd v) sq)
    exact (card_insert_le _ _).trans (by nlinarith)
  let star:= fun v => T.edgeFinset.filter fun a => v ∈ a
  have ss (v) : (star v).card ≤ d:= (inc_graph T v).le.trans ((T.degree_le_maxDegree v).trans deg)
  induction e using Sym2.inductionOn with
  | _ x y =>
    have cover : F.filter (clash T s(x,y)) ⊆ (ball x ∪ ball y).biUnion star:= by
      intro f hf
      obtain ⟨mem,i,hi,j,hj,p⟩ := mem_filter.mp hf
      have bj : j ∈ ball i:= by
        rcases p with rfl|a|⟨z,u,v⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ ((T.mem_neighborFinset _ _).mpr a))
        · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
            ⟨z,(T.mem_neighborFinset _ _).mpr u,(T.mem_neighborFinset _ _).mpr v.symm⟩))
      refine mem_biUnion.mpr ⟨j,?_,mem_filter.mpr ⟨sub mem,hj⟩⟩
      rcases Sym2.mem_iff.mp hi with rfl|rfl
      · exact mem_union_left _ bj
      · exact mem_union_right _ bj
    have len:= (card_union_le _ _).trans (Nat.add_le_add (size x) (size y))
    apply (card_le_card cover).trans
    apply (card_biUnion_le_card_mul _ star d (fun i _ => ss i)).trans
    exact (Nat.mul_le_mul_right d len).trans (by ring_nf; exact le_rfl)
theorem separated (T : SimpleGraph (Fin n)) (d : ℕ) (hd : 3 ≤ d) (deg : T.maxDegree ≤ d)
    (m : ℕ) (F : Finset (E n)) (sub : F ⊆ T.edgeFinset) (room : m*(4*d^3) ≤ F.card) :
    ∃ D ⊆ F, D.card = m ∧ ∀ e ∈ D, ∀ f ∈ D, clash T e f → e = f:= by
  induction m generalizing F with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at room
    have hp : 0 < 4*d^3:= by positivity
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
    let G:= F \ F.filter (clash T e)
    have small:= clashBound T d hd deg F sub e
    have len : m*(4*d^3) ≤ G.card:= by
      unfold G
      rw [card_sdiff_of_subset (filter_subset _ _)]
      omega
    obtain ⟨D,hD,sz,far⟩ := ih G ((sdiff_subset).trans sub) len
    have clean (y) (hy : y ∈ D) : ¬ clash T e y:= by
      obtain ⟨mem,no⟩ := mem_sdiff.mp (hD hy)
      exact fun h => no (mem_filter.mpr ⟨mem,h⟩)
    have ne : e ∉ D:= by
      intro h
      apply clean e h
      induction e using Sym2.inductionOn with
      | _ i j => exact ⟨i,by simp,i,by simp,Or.inl rfl⟩
    refine ⟨insert e D,insert_subset he (hD.trans sdiff_subset),by rw [card_insert_of_notMem ne,sz],?_⟩
    intro x hx y hy c
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · rfl
    · exact (clean _ b c).elim
    · exact (clean _ a (clashSym c)).elim
    · exact far _ a _ b c
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {k : ℕ}
lemma enumerate {A : Type} (F : A → E n) (H : SimpleGraph (Fin n))
    (sub : ∀ i, F i ∈ H.edgeFinset) (matchF : ∀ i j, incident (F i) (F j) → i = j) :
    ∃ u : A × Bool → Fin n, Function.Injective u ∧
      (∀ i, s(u (i,false),u (i,true)) = F i) ∧ (∀ i b, u (i,b) ∈ F i):= by
  have dec (i : A) : ∃ x y, s(x,y) = F i:= by
    generalize F i = e
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a,b,rfl⟩
  choose x y eqn using dec
  let u:= fun z : A × Bool => if z.2 then y z.1 else x z.1
  have mem (i : A) (b : Bool) : u (i,b) ∈ F i:= by
    rw [← eqn i]
    cases b <;> simp [u]
  refine ⟨u,?_,fun i => eqn i,mem⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have a:= matchF i j ⟨_,mem i b,eq.symm ▸ mem j c⟩
  subst j
  have adj : H.Adj (x i) (y i):= by
    have z:= sub i
    rw [← eqn i] at z
    simpa using z
  cases b <;> cases c <;> simp [u,adj.ne,adj.ne.symm] at eq ⊢
theorem prescribe (T : SimpleGraph (Fin k)) (Y : SimpleGraph (Fin n)) (tree : T.IsTree)
    (D : Finset (E k)) (B : Finset (E n)) (len : D.card = B.card) (pos : D.Nonempty)
    (td : D ⊆ T.edgeFinset) (yb : B ⊆ Y.edgeFinset)
    (far : ∀ e ∈ D, ∀ f ∈ D, clash T e f → e = f)
    (mb : ∀ e ∈ B, ∀ f ∈ B, incident e f → e = f)
    (S : Finset (Fin k)) (inside : ∀ e ∈ D, ∀ v ∈ e, v ∈ S) :
    ∃ (U : Finset (Fin k)) (g : Fin k → Fin n), U.Nonempty ∧ U ⊆ S ∧ Places T Y U g ∧
      (∀ i ∈ U, ∀ j ∈ U, T.Adj i j → s(g i,g j) ∈ B) ∧
      (∀ e ∈ B, ∃ i ∈ U, ∃ j ∈ U, T.Adj i j ∧ s(g i,g j) = e) ∧
      ∀ y ∈ S \ U, ∀ v ∈ U, ∀ z ∈ U, T.Adj v y → T.Adj z y → v = z:= by
  let σ : D ≃ B:= Fintype.equivOfCardEq (by simpa using len)
  obtain ⟨u,iu,eu,mu⟩ := enumerate (fun i : D => i.val) T (fun i => td i.property) (by
    intro i j h
    obtain ⟨v,a,b⟩ := h
    exact Subtype.ext (far _ i.property _ j.property ⟨v,a,v,b,Or.inl rfl⟩))
  obtain ⟨v,iv,ev,_⟩ := enumerate (fun i : D => (σ i).val) Y (fun i => yb (σ i).property)
    (fun i j h => σ.injective (Subtype.ext (mb _ (σ i).property _ (σ j).property h)))
  obtain ⟨a,ha⟩ := pos
  let _ : Nonempty (D × Bool):= ⟨⟨⟨a,ha⟩,false⟩⟩
  let U:= univ.image u
  let g:= v ∘ Function.invFun u
  have gu (i) : g (u i) = v i:= congrArg v (Function.leftInverse_invFun iu i)
  have uu (i) : u i ∈ U:= mem_image_of_mem _ (mem_univ _)
  have edge (i : D) : T.Adj (u (i,false)) (u (i,true)):= by
    have z:= td i.property
    rw [← eu i] at z
    simpa using z
  have hit (x) (hx : x ∈ U) (y) (hy : y ∈ U) (adj : T.Adj x y) : s(g x,g y) ∈ B:= by
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp hy
    have eq : i = j:= Subtype.ext (far _ i.property _ j.property
      ⟨_,mu i b,_,mu j c,Or.inr (Or.inl adj)⟩)
    subst j
    rw [gu,gu]
    cases b <;> cases c
    · exact (adj.ne rfl).elim
    · rw [ev]; exact (σ i).property
    · rw [Sym2.eq_swap,ev]; exact (σ i).property
    · exact (adj.ne rfl).elim
  refine ⟨U,g,⟨_,uu (⟨a,ha⟩,false)⟩,?_,⟨?_,?_⟩,hit,?_,?_⟩
  · intro x hx
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hx
    exact inside _ i.property _ (mu i b)
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [gu,gu] at h
    exact congrArg u (iv h)
  · intro x hx y hy adj
    simpa using yb (hit x hx y hy adj)
  · intro e he
    obtain ⟨i,h⟩ := σ.surjective ⟨e,he⟩
    refine ⟨_,uu (i,false),_,uu (i,true),edge i,?_⟩
    rw [gu,gu,ev,h]
  · intro y hy x hx z hz xy zy
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp hz
    have eq : i = j:= Subtype.ext (far _ i.property _ j.property
      ⟨_,mu i b,_,mu j c,Or.inr (Or.inr ⟨y,xy,zy⟩)⟩)
    subst j
    have link : Linked T {u (i,true),u (i,false)} :=
      link_step (S:= {u (i,false)}) (by
        intro H _ x hx z hz
        rw [mem_singleton.mp hx,mem_singleton.mp hz]) (mem_singleton_self _) (edge i)
    have pair (r : Bool) : u (i,r) ∈ ({u (i,true),u (i,false)} : Finset _):= by cases r <;> simp
    apply unique_old tree link (pair c) _ zy _ (pair b) xy
    intro h
    apply (mem_sdiff.mp hy).2
    rcases mem_insert.mp h with rfl|h
    · exact uu _
    · rw [mem_singleton.mp h]; exact uu _
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {k : ℕ}
def Ready (T : SimpleGraph (Fin k)) (Y : SimpleGraph (Fin n)) (B : Finset (E n))
    (w : ℕ) (U : Finset (Fin k)) (g : Fin k → Fin n) :=
  Places T Y U g ∧ (∀ i ∈ U, ∀ j ∈ U, T.Adj i j → s(g i,g j) ∈ B) ∧
  (∀ e ∈ B, ∃ i ∈ U, ∃ j ∈ U, T.Adj i j ∧ s(g i,g j) = e) ∧
  U.Nonempty ∧ ∃ S : Finset (Fin k), S.card ≤ w ∧ U ⊆ S ∧ Linked T S ∧
    ∀ y ∈ S \ U, ∀ v ∈ U, ∀ z ∈ U, T.Adj v y → T.Adj z y → v = z
theorem ready (T : SimpleGraph (Fin k)) (Y : SimpleGraph (Fin n)) (B : Finset (E n))
    (d w : ℕ) (hn : 0 < n) (hd : 3 ≤ d) (tree : T.IsTree) (deg : T.maxDegree ≤ d)
    (size : w ≤ k) (room : B.card*(4*d^3) < w) (yb : B ⊆ Y.edgeFinset)
    (matchB : ∀ e ∈ B, ∀ f ∈ B, incident e f → e = f) :
    ∃ U g, Ready T Y B w U g:= by
  by_cases emp : B = ∅
  · subst B
    let v : Fin k:= ⟨0,by omega⟩
    let z : Fin n:= ⟨0,hn⟩
    refine ⟨{v},fun _ => z,⟨?_,?_⟩,?_,by simp,⟨v,mem_singleton_self _⟩,
      {v},by simp; omega,Subset.rfl,?_,by simp⟩
    · intro x hx y hy _
      simp only [SetLike.mem_coe,mem_singleton] at hx hy
      exact hx.trans hy.symm
    · intro x hx y hy h
      rw [mem_singleton.mp hx,mem_singleton.mp hy] at h
      exact (h.ne rfl).elim
    · intro x hx y hy h
      rw [mem_singleton.mp hx,mem_singleton.mp hy] at h
      exact (h.ne rfl).elim
    · intro H _ x hx y hy
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
  obtain ⟨S,F,sz,lk,cnt,sub,inside⟩ := grow T tree (w-1) (by omega)
  obtain ⟨D,df,len,far⟩ := separated T d hd deg B.card F sub (by omega)
  have ne : D.Nonempty:= card_pos.mp (len.symm ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr emp))
  obtain ⟨U,g,hU,us,pl,edges,allB,unique⟩ := prescribe T Y tree D B len ne (df.trans sub)
    yb far matchB S (fun e he => inside e (df he))
  exact ⟨U,g,pl,edges,allB,hU,S,by omega,us,lk,unique⟩
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
set_option maxHeartbeats 800000 in
theorem batch (G H : SimpleGraph (Fin n)) (B : Finset (E n)) (L : Finset ℕ)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (b c d w r e : ℕ)
    (hn : 0 < n) (hd : 3 ≤ d) (hc : 0 < c) (space : 2*b+B.card/c < L.card)
    (deg : ∀ i, (near B i).card ≤ b)
    (nl : ∀ i, s(i,i) ∉ B) (dis : Disjoint H.edgeFinset B)
    (loss : ∀ i, (G.neighborFinset i \ H.neighborFinset i).card ≤ b)
    (mindeg : ∀ i, r+b+w ≤ (G.neighborFinset i).card)
    (co : ∀ i j, i ≠ j → w+2*e+2*b < (G.neighborFinset i ∩ G.neighborFinset j).card)
    (room : 2*e < r)
    (exc : ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad G U (r+b)).card ≤ b)
    (quota : L.card*d ≤ e) (big : b*d+b+e+1 < r) (enough : c*(4*d^3) < w)
    (trees : ∀ k ∈ L, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧ 2*k ≤ n)
    (wk : ∀ k ∈ L, w ≤ k) :
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k ∈ L, Function.Injective (f k)) ∧
      (∀ k ∈ L, ∀ l ∈ L, k ≠ l →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      B ⊆ L.biUnion (fun k => ((T k).map (f k)).edgeFinset) ∧
      L.biUnion (fun k => ((T k).map (f k)).edgeFinset) ⊆ H.edgeFinset ∪ B:= by
  obtain ⟨M,allM,sep,cap,mt⟩ := matchings B L b c deg hc space
  have sub (k) (hk : k ∈ L) : M k ⊆ B:= fun x hx =>
    allM ▸ (mem_biUnion.mpr ⟨k,hk,hx⟩ : x ∈ L.biUnion M)
  let Y:= fun k => H ⊔ fromEdgeSet (↑(M k) : Set (E n))
  have spec (k) (i j : Fin n) : (Y k).Adj i j ↔ H.Adj i j ∨ s(i,j) ∈ M k ∧ i ≠ j:= by
    unfold Y
    rw [sup_adj,fromEdgeSet_adj]
    rfl
  clear_value Y
  have priv (k) (hk : k ∈ L) : M k ⊆ (Y k).edgeFinset:= by
    intro x
    induction x using Sym2.inductionOn with
    | _ i j =>
      intro hx
      exact mem_edgeFinset.mpr ((spec k i j).mpr (Or.inr ⟨hx,by
        rintro rfl
        exact nl _ (sub _ hk hx)⟩))
  have prep (k : ℕ) : ∃ U g, k ∈ L → Ready (T k) (Y k) (M k) w U g:= by
    by_cases hk : k ∈ L
    · obtain ⟨U,g,z⟩ := ready (T k) (Y k) (M k) d w hn hd (trees k hk).1 (trees k hk).2.1
        (wk k hk) ((Nat.mul_le_mul_right _ (cap k)).trans_lt enough) (priv k hk) (mt k)
      exact ⟨U,g,fun _ => z⟩
    · exact ⟨∅,fun _ => ⟨0,hn⟩,fun h => (hk h).elim⟩
  choose U g ok using prep
  have own : ∀ k ∈ L, ∀ j ∈ L, k ≠ j → ∀ x ∈ U k, ∀ y ∈ U k, (T k).Adj x y →
      ¬ (Y j).Adj (g k x) (g k y):= by
    intro k hk j hj ne x hx y hy a other
    have z:= (ok k hk).2.1 x hx y hy a
    rcases (spec _ _ _).mp other with h|h
    · exact Finset.disjoint_left.mp dis (mem_edgeFinset.mpr h) (sub k hk z)
    · exact Finset.disjoint_left.mp (sep hk hj ne) z h.1
  obtain ⟨md,cm,ex⟩ := trimmed G H b r w e loss mindeg co room exc
  obtain ⟨f,valid,pairs⟩ := Cap04.spare H Y T L d b r e w U g hn quota big md cm ex
    (fun k _ _ _ h => (spec k _ _).mpr (Or.inl h)) trees (fun k hk => (ok k hk).1) own
    (fun k hk => (ok k hk).2.2.2)
  refine ⟨f,fun k hk => (valid k hk).1,pairs,?_,?_⟩
  · intro x hx
    obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp (show x ∈ L.biUnion M by rwa [allM])
    obtain ⟨i,hi,j,hj,a,eq⟩ := (ok k hk).2.2.1 x hx'
    obtain ⟨inj,_,fix⟩ := valid k hk
    refine mem_biUnion.mpr ⟨k,hk,?_⟩
    rw [← eq,← fix _ hi,← fix _ hj]
    exact mem_edgeFinset.mpr ((map_adj' _ _ _ _).mpr
      ⟨fun h => a.ne (inj h),i,j,a,rfl,rfl⟩)
  · intro x hx
    obtain ⟨k,hk,mem⟩ := mem_biUnion.mp hx
    have ay:= edgeFinset_mono (valid k hk).2.1 mem
    clear hx mem
    induction x using Sym2.inductionOn with
    | _ i j =>
      rcases (spec _ _ _).mp (mem_edgeFinset.mp ay) with h|h
      · exact mem_union_left _ (mem_edgeFinset.mpr h)
      · exact mem_union_right _ (sub k hk h.1)
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {K : Type}
theorem repair (X C : K → Finset (Fin n)) (J : Finset K) (a b : ℕ)
    {err : ℝ} (hn : 0 < n) (ha : 0 < a) (he : 0 ≤ err)
    (tx : PairTest X J err) (tc : PairTest C J err)
    (xc : ∀ k ∈ J, (X k).card ≤ 100000*a)
    (cc : ∀ k ∈ J, 1000*(C k).card ≤ 485*n)
    (mass : ∀ i, (col X J i).card ≤ 3130*a)
    (occ : ∀ i, 100000*(col C J i).card ≤ 1520*n)
    (margin : 2*((J.card:ℝ)*(n+J.card*err)) ≤ b*(a:ℝ)^2)
    (G : SimpleGraph (Fin n)) (Q : Finset (E n)) (nq : ∀ i, s(i,i) ∉ Q)
    (L : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) (c d w r e : ℕ)
    (hd : 3 ≤ d) (hc : 0 < c) (space : 2*b+(n*b)/c < L.card)
    (mindeg : ∀ i, r+b+w ≤ (G.neighborFinset i).card)
    (co : ∀ i j, i ≠ j → w+2*e+2*b < (G.neighborFinset i ∩ G.neighborFinset j).card)
    (room : 2*e < r)
    (exc : ∀ U : Finset (Fin n), 2*U.card ≤ n → (bad G U (r+b)).card ≤ b)
    (quota : L.card*d ≤ e) (big : b*d+b+e+1 < r) (enough : c*(4*d^3) < w)
    (trees : ∀ k ∈ L, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧ 2*k ≤ n)
    (wk : ∀ k ∈ L, w ≤ k) :
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k ∈ L, Function.Injective (f k)) ∧
      (∀ k ∈ L, ∀ l ∈ L, k ≠ l →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      let U:= L.biUnion fun k => ((T k).map (f k)).edgeFinset
      U ⊆ G.edgeFinset ∪ Q ∧ (∀ i, (near U i).card ≤ e) ∧
      ∀ i z, s(i,z) ∈ G.edgeFinset ∪ Q → 1530*a ≤ countAt C (col X J i) z → s(i,z) ∈ U:= by
  let A:= G.edgeFinset ∪ Q
  let wrong:= fun i z => 1530*a ≤ countAt C (col X J i) z
  let B:= A.filter fun t => ∃ i z, t = s(i,z) ∧ wrong i z
  have deg (i) : (near B i).card ≤ b:= by
    apply le_trans _ (sparseFaults X C J a b hn ha he tx tc xc cc mass occ margin i)
    apply card_le_card
    intro z hz
    obtain ⟨_,x,y,eq,h⟩ := mem_filter.mp (near_iff.mp hz)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  have bound : B.card ≤ n*b:= by
    have sub : B ⊆ univ.biUnion (fun i : Fin n => B.filter fun t => i ∈ t):= by
      intro t
      induction t using Sym2.inductionOn with
      | _ i j =>
        intro h
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h,by simp⟩⟩
    apply (card_le_card sub).trans
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ (fun i : Fin n => B.filter fun t => i ∈ t) b
        (fun i _ => (near_card B i).symm.le.trans (deg i))
  have nl (i) : s(i,i) ∉ B:= by
    intro h
    rcases mem_union.mp (mem_filter.mp h).1 with hg|hq
    · exact (show G.Adj i i from mem_edgeFinset.mp hg).ne rfl
    · exact nq i hq
  let H:= G.deleteEdges (↑B : Set (E n))
  have info (i j) : H.Adj i j ↔ G.Adj i j ∧ s(i,j) ∉ B:= deleteEdges_adj
  clear_value H
  have dis : Disjoint H.edgeFinset B:= by
    apply Finset.disjoint_left.mpr
    intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      intro h
      exact ((info _ _).mp (mem_edgeFinset.mp h)).2
  have loss (i) : (G.neighborFinset i \ H.neighborFinset i).card ≤ b:= by
    apply le_trans _ (deg i)
    apply card_le_card
    intro v hv
    obtain ⟨p,q⟩ := mem_sdiff.mp hv
    apply near_iff.mpr
    by_contra h
    exact q ((H.mem_neighborFinset _ _).mpr ((info _ _).mpr
      ⟨(G.mem_neighborFinset _ _).mp p,h⟩))
  have size : 2*b+B.card/c < L.card :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right bound) _) space
  obtain ⟨f,inj,pairs,cover,sub⟩ := batch G H B L T b c d w r e hn hd hc size deg nl dis
    loss mindeg co room exc quota big enough trees wk
  refine ⟨f,inj,pairs,?_,?_,?_⟩
  · intro t ht
    rcases mem_union.mp (sub ht) with h|h
    · exact mem_union_left _ (edgeFinset_mono (show H ≤ G from fun _ _ a =>
        ((info _ _).mp a).1) h)
    · exact (mem_filter.mp h).1
  · intro i
    let V:= fun k => ((T k).map (f k)).neighborFinset i
    have inc : near (L.biUnion fun k => ((T k).map (f k)).edgeFinset) i ⊆ L.biUnion V:= by
      intro v hv
      obtain ⟨k,hk,hit⟩ := mem_biUnion.mp (near_iff.mp hv)
      exact mem_biUnion.mpr ⟨k,hk,(((T k).map (f k)).mem_neighborFinset _ _).mpr
        (mem_edgeFinset.mp hit)⟩
    refine (card_le_card inc).trans ((card_biUnion_le_card_mul L V d ?_).trans quota)
    intro k hk
    exact (imageDegree (T k) (f k) (inj k hk) i).trans (trees k hk).2.1
  · exact fun i z h a' => cover (mem_filter.mpr ⟨h,i,z,rfl,a'⟩)
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {I : Finset ℕ} {R : SimpleGraph (Fin n)}
    {T : (k : ℕ) → SimpleGraph (Fin k)}
    {A : (k : I) → Finset (Fin k)} {P : (k : I) → Fin k → Fin k}
    {f : (k : I) → Fin k → Fin n}
lemma bodyMap (k : ℕ) (T : SimpleGraph (Fin k)) (g : Fin k → Fin n)
    (inj : Function.Injective g) : body T ∅ g = (T.map g).edgeSet:= by
  ext t
  induction t using Sym2.inductionOn with
  | _ x y =>
    change _ ↔ (T.map g).Adj x y
    rw [map_adj']
    constructor
    · rintro ⟨i,j,h,_,_,eq⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨fun z => h.ne (inj z),i,j,h,rfl,rfl⟩
      · exact ⟨fun z => h.symm.ne (inj z),j,i,h.symm,rfl,rfl⟩
    · rintro ⟨_,i,j,h,rfl,rfl⟩
      exact ⟨i,j,h,by simp,by simp,rfl⟩
set_option maxHeartbeats 800000 in
theorem glue (L : Finset ℕ) (G Q : Finset (E n)) (sub : L ⊆ I)
    (cut : ∀ k : I, Cut (T k) (A k) (P k)) (whole : ∀ k : I, k.val ∈ L → A k = ∅)
    (embed : ∀ k : I, k.val ∉ L → Set.InjOn (f k) (↑(univ \ A k) : Set (Fin k)))
    (orig : ∀ k : I, k.val ∉ L → body (T k) (A k) (f k) ⊆ R.edgeSet)
    (sep : ∀ k l : I, k.val ∉ L → l.val ∉ L → k.val < l.val →
      Disjoint (body (T k) (A k) (f k)) (body (T l) (A l) (f l)))
    (free : ∀ z, z ∈ G ∪ Q ↔ z ∈ R.edgeSet ∧
      ∀ k : I, k.val ∉ L → z ∉ body (T k) (A k) (f k))
    (g : (k : ℕ) → Fin k → Fin n)
    (inj : ∀ k ∈ L, Function.Injective (g k))
    (pairs : ∀ k ∈ L, ∀ l ∈ L, k ≠ l →
      Disjoint ((T k).map (g k)).edgeSet ((T l).map (g l)).edgeSet)
    (used : L.biUnion (fun k => ((T k).map (g k)).edgeFinset) ⊆ G ∪ Q) :
    ∃ h : (k : I) → Fin k → Fin n, Placed R T A P h ∧
      (∀ k, tags (A k) (P k) (h k) = tags (A k) (P k) (f k)) ∧
      (∀ k : I, k.val ∉ L → h k = f k) ∧
      residual R T A h = (G ∪ Q) \ L.biUnion (fun k => ((T k).map (g k)).edgeFinset):= by
  let h:= fun k : I => if k.val ∈ L then g k else f k
  have out (k : I) (hk : k.val ∉ L) : h k = f k:= if_neg hk
  have inside (k : I) (hk : k.val ∈ L) :
      body (T k) (A k) (h k) = ((T k).map (g k)).edgeSet:= by
    rw [whole k hk,show h k = g k from if_pos hk,bodyMap _ _ _ (inj _ hk)]
  have avail (k : I) (hk : k.val ∈ L) (z) (hz : z ∈ body (T k) (A k) (h k)) :
      z ∈ G ∪ Q:= by
    rw [inside k hk] at hz
    exact used (mem_biUnion.mpr ⟨k.val,hk,mem_edgeFinset.mpr hz⟩)
  refine ⟨h,⟨cut,?_,?_,?_⟩,?_,out,?_⟩
  · intro k
    by_cases hk : k.val ∈ L
    · rw [show h k = g k from if_pos hk]
      exact (inj _ hk).injOn
    · rw [out k hk]
      exact embed k hk
  · intro k z hz
    by_cases hk : k.val ∈ L
    · exact ((free z).mp (avail k hk z hz)).1
    · rw [out k hk] at hz
      exact orig k hk hz
  · intro k l lt
    apply Set.disjoint_left.mpr
    intro z a b
    by_cases hk : k.val ∈ L
    · by_cases hl : l.val ∈ L
      · rw [inside _ hk] at a
        rw [inside _ hl] at b
        exact Set.disjoint_left.mp (pairs _ hk _ hl lt.ne) a b
      · rw [out _ hl] at b
        exact ((free z).mp (avail k hk z a)).2 l hl b
    · rw [out _ hk] at a
      by_cases hl : l.val ∈ L
      · exact ((free z).mp (avail l hl z b)).2 k hk a
      · rw [out _ hl] at b
        exact Set.disjoint_left.mp (sep k l hk hl lt) a b
  · intro k
    by_cases hk : k.val ∈ L
    · simp [tags,whole _ hk]
    · rw [out _ hk]
  · ext z
    simp only [Cap04.residual,mem_sdiff,mem_biUnion,mem_univ,true_and,mem_edges,mem_edgeFinset,
      not_exists,not_and,free]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨⟨a,fun k hk => ?_⟩,fun k hk => ?_⟩
      · rw [← out _ hk]
        exact b k
      · let j : I:= ⟨k,sub hk⟩
        have no:= b j
        rw [inside j hk] at no
        exact no
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun k => ?_⟩
      by_cases hk : k.val ∈ L
      · rw [inside k hk]
        exact c k hk
      · rw [out k hk]
        exact b k hk
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {I : Finset ℕ} {R : SimpleGraph (Fin n)}
    {T : (k : ℕ) → SimpleGraph (Fin k)}
def Tested (a d : ℕ) (R : SimpleGraph (Fin n)) (I : Finset ℕ)
    (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ (A : (k : I) → Finset (Fin k)) (P : (k : I) → Fin k → Fin k)
    (f : (k : I) → Fin k → Fin n) (J : Finset I) (L : Finset ℕ)
    (G : SimpleGraph (Fin n)) (Q : Finset (E n)) (D W : Cap04.Rel n)
    (b c w r e s t : ℕ) (x α lam : ℝ),
    let X:= fun k => tags (A k) (P k) (f k)
    let C:= fun k => core (A k) (f k)
    let err:= α*n
    L ⊆ I ∧ (∀ k ∈ J, k.val ∉ L) ∧ (∀ k ∉ J, A k = ∅) ∧
    (∀ k : I, Cut (T k) (A k) (P k)) ∧
    (∀ k : I, k.val ∉ L → Set.InjOn (f k) (↑(univ \ A k) : Set (Fin k))) ∧
    (∀ k : I, k.val ∉ L → body (T k) (A k) (f k) ⊆ R.edgeSet) ∧
    (∀ k l : I, k.val ∉ L → l.val ∉ L → k.val < l.val →
      Disjoint (body (T k) (A k) (f k)) (body (T l) (A l) (f l))) ∧
    (∀ z, z ∈ G.edgeFinset ∪ Q ↔ z ∈ R.edgeSet ∧
      ∀ k : I, k.val ∉ L → z ∉ body (T k) (A k) (f k)) ∧
    (∀ i, (near Q i).card ≤ s) ∧
    0 ≤ err ∧ PairTest X J err ∧ PairTest C J err ∧
    (∀ k ∈ J, (X k).card ≤ 100000*a) ∧ (∀ k ∈ J, 1000*(C k).card ≤ 485*n) ∧
    J.card = n/32 ∧ x*n ≤ a ∧ (a:ℝ) ≤ x*n+1 ∧ 100000*err ≤ n ∧ 2000*err ≤ a ∧
    (∀ i, |((col X J i).card:ℝ) - 100000*a*J.card/n| ≤ err) ∧
    (∀ z, ((col C J z).card:ℝ) ≤ J.card*(485/1000:ℝ)+err) ∧
    (∀ k ∈ J, ∀ i, ((out G.edgeFinset W i ∩ C k).card:ℝ) ≤
      (out G.edgeFinset W i).card*((C k).card:ℝ)/n+err) ∧
    (∀ k ∈ J, ∀ z, ((X k ∩ near G.edgeFinset z).card:ℝ) ≤
      (near G.edgeFinset z).card*((X k).card:ℝ)/n+err) ∧
    Tournament D ∧ (∀ i j, D i j → W i j) ∧
    (∀ i, |((out G.edgeFinset D i).card:ℝ)-3125*x*n| ≤ lam*n) ∧
    (∀ i, (out G.edgeFinset W i).card ≤ 3130*a) ∧
    (∀ i, 200000000*(near G.edgeFinset i).card ≤ n) ∧
    (∀ i j, i ≠ j → 2*t+4*s ≤ (ways G.edgeFinset D W i j).card) ∧
    err+3125+100000*a/n+lam*n ≤ t ∧ err+3125+100000*a/n+3125 ≤ 5*a ∧
    1000*s ≤ a ∧ e ≤ s ∧ 2*((J.card:ℝ)*(n+J.card*err)) ≤ b*(a:ℝ)^2 ∧
    0 < c ∧ 2*b+(n*b)/c < L.card ∧
    (∀ i, r+b+w ≤ (G.neighborFinset i).card) ∧
    (∀ i j, i ≠ j → w+2*e+2*b < (G.neighborFinset i ∩ G.neighborFinset j).card) ∧
    2*e < r ∧ (∀ U : Finset (Fin n), 2*U.card ≤ n → (bad G U (r+b)).card ≤ b) ∧
    L.card*d ≤ e ∧ b*d+b+e+1 < r ∧ c*(4*d^3) < w ∧
    (∀ k ∈ L, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧ 2*k ≤ n) ∧
    ∀ k ∈ L, w ≤ k
set_option maxHeartbeats 2400000 in
theorem construct {a d : ℕ} (hn : 0 < n) (ha : 0 < a) (hd : 3 ≤ d)
    (input : Tested a d R I T) : Witness a R I T:= by
  obtain ⟨A,P,f,J,L,G,Q,D,W,b,c,w,r,e,s,t,x,α,lam,sub,jl,outside,cut,embed,orig,sep,free,
    add,he,tx,tc,xc,cc,hj,ax,xa,small,tiny,mass,occ,row,mix,dir,wide,orient,ow,ng,waysOK,
    fine,coarse,edits,es,margin,hc,space,mindeg,co,room,exc,quota,big,enough,trees,wk⟩ := input
  let X:= fun k => tags (A k) (P k) (f k)
  let C:= fun k => core (A k) (f k)
  have bounds (i):= testers (by positivity : (0:ℝ) < n) hj ax xa small (mass i) (occ i)
  have val (i):= demand (bounds i).1 (orient i) (by rw [abs_le]; constructor <;> linarith only [ax,xa])
    fine coarse edits
  have nq (i) : s(i,i) ∉ Q:= fun h =>
    (show R.Adj i i from ((free _).mp (mem_union_right _ h)).1).ne rfl
  obtain ⟨g,inj,pairs,used,rem,covered⟩ := repair X C J a b hn ha he tx tc xc cc
    (fun i => (val i).2.1) (fun i => (bounds i).2) margin G Q nq L T c d w r e hd hc space
    mindeg co room exc quota big enough trees wk
  have whole (k : I) (hk : k.val ∈ L):= outside k (fun h => jl k h hk)
  obtain ⟨h,pl,tag,same,post⟩ := glue L G.edgeFinset Q sub cut whole embed orig sep free g inj pairs used
  have me (i) : members A P h i = col X J i:= by
    rw [members_col J outside]
    simp only [tag,X]
  have y (k) (hk : k ∈ J) : core (A k) (h k) = C k:= by rw [same k (jl k hk)]
  have cross (k) (hk : k ∈ J) (i) :=
    intersections (by positivity : (0:ℝ) < n)
      (by exact_mod_cast ow i : ((out G.edgeFinset W i).card:ℝ) ≤ 3130*a)
      (by exact_mod_cast cc k hk : (1000:ℝ)*(C k).card ≤ 485*n)
      (by exact_mod_cast ng i : (200000000:ℝ)*(near G.edgeFinset i).card ≤ n)
      (by exact_mod_cast xc k hk : ((X k).card:ℝ) ≤ 100000*a)
      (by positivity) (by positivity) tiny (row k hk i) (mix k hk i)
  apply makeWitness a s t pl G.edgeFinset Q _ D W dir wide (fun i => (rem i).trans es)
    add post edits
  · intro i; rw [me]; exact (val i).1
  · intro i; rw [me]; exact (val i).2.1
  · intro i; rw [me]; exact (val i).2.2.1
  · intro i; rw [me]; exact (val i).2.2.2.1
  · exact waysOK
  · intro i k hk
    rw [me] at hk
    have m:= (mem_filter.mp hk).1
    rw [y k m]
    exact (cross k m i).1
  · intro i z hz hz'
    apply covered i z hz
    rw [me] at hz'
    apply hz'.trans
    apply card_le_card
    intro k hk
    obtain ⟨mem,p⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem,by rw [← y k (mem_filter.mp mem).1]; exact p⟩
  · intro k z
    rw [tag]
    by_cases hk : k ∈ J
    · exact (cross k hk z).2
    · simp [tags,outside k hk]
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
def TestedPacking : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (R : SimpleGraph (Fin n)) (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  I ⊆ Finset.Icc ((n+3)/4) (n/2) → n/20 ≤ I.card →
  ∑ k ∈ I, (k-1) = R.edgeFinset.card →
  let p:= (R.edgeFinset.card : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(R.degree v : ℝ)-p*n| ≤ δ*n) →
  (∀ u v, u ≠ v →
    |((Finset.univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ)-p^2*n| ≤ δ*n) →
  (∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
    n/210 ≤ (Finset.univ.filter (fun v => (T k).degree v = 1)).card) →
  ∀ (a : ℕ), 12 ≤ a → scale d ≤ a → n ≤ scale d * a →
  a = n / scale d + 1 →
  Tested a d R I T
theorem coreOfTests (main : TestedPacking) : Cap04.CorePacking:= by
  intro d hd
  obtain ⟨δ,hδ,N,H⟩ := main d hd
  refine ⟨δ,hδ,N,?_⟩
  intro n hn hp R I T sub many eq p lo hi deg co trees a ha large top defa
  exact construct hp (by omega : 0 < a) hd
    (H n hn hp R I T sub many eq lo hi deg co trees a ha large top defa)
theorem reduce (main : TestedPacking) :
    LeafReduction.H1 :=
  Cap04.reduce (coreOfTests main)
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {A K V : Type} [DecidableEq V] [Fintype A] [Fintype K]
def smooth (p : A → ℝ) (f : (V → A) → ℝ) : List V → (V → A) → ℝ
  | [], x => f x
  | i::l, x => ∑ a, p a * smooth p f l (Function.update x i a)
theorem variation (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (f : (V → A) → ℝ) (i : V) (b : ℝ)
    (osc : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x ≤ f y + b)
    (l : List V) (x y : V → A) (same : ∀ j, j ≠ i → x j = y j) :
    smooth p f l x ≤ smooth p f l y + b:= by
  induction l generalizing x y with
  | nil => exact osc x y same
  | cons j l ih =>
    simp only [smooth]
    calc
      _ ≤ ∑ a, p a * (smooth p f l (Function.update y j a) + b):= by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _ _ ?_) (hp a)
        intro k hk
        by_cases h : k = j
        · subst k; simp
        · simp [Function.update_of_ne h,same k hk]
      _ = _:= by simp only [mul_add,sum_add_distrib,← sum_mul,total,one_mul]
set_option maxHeartbeats 800000 in
theorem selectLabels (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (f : K → (V → A) → ℝ) (B : K → Finset V) (l : List V)
    (size : ∀ k, (l.filter fun i => i ∈ B k).length ≤ 2*n)
    (osc : ∀ k i x y, (∀ j, j ≠ i → x j = y j) →
      f k x ≤ f k y + if i ∈ B k then 1 else 0)
    (x₀ : V → A) (u : ℝ) (big : (Fintype.card K:ℝ)*(24*(n:ℝ))^3 < u^6)
    (hu : 0 ≤ u) : ∃ x, ∀ k, |f k x - smooth p (f k) l x₀| < u:= by
  let valid:= fun (j : ℕ) (z : List V × (V → A)) => z.1.length + j = l.length
  let val:= fun (z : List V × (V → A)) k =>
    smooth p (f k) z.1 z.2 - smooth p (f k) l x₀
  let rem:= fun (z : List V × (V → A)) k => (z.1.filter fun i => i ∈ B k).length
  suffices ex : ∃ z, valid l.length z ∧ ∀ k, |val z k| < u by
    obtain ⟨⟨r,x⟩,h,good⟩ := ex
    have eq : r = []:= by simpa [valid] using h
    subst r
    exact ⟨x,good⟩
  apply simultaneous l.length valid val rem (l,x₀) rfl (fun _ => sub_self _) size p hp tot _ u big hu
  intro j hj z hz
  obtain ⟨r,x⟩ := z
  cases r with
  | nil => simp [valid] at hz; omega
  | cons i r =>
    let next:= fun a => (r,Function.update x i a)
    let F:= fun k a => smooth p (f k) r (Function.update x i a)
    let μ:= fun k => ∑ a, p a * F k a
    let b:= fun k => if i ∈ B k then (1:ℝ) else 0
    have bounds (k) (a) : |F k a - μ k| ≤ b k:= by
      have h (v w) : F k v ≤ F k w + b k:= by
        apply variation p hp tot _ i _ (osc k i)
        intro z h
        simp [Function.update_of_ne h]
      rw [abs_le]
      constructor
      · have le : μ k ≤ F k a + b k:= by
          calc
            _ ≤ ∑ w, p w * (F k a + b k):= sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (h w a) (hp w)
            _ = _:= by rw [← sum_mul,tot,one_mul]
        linarith
      · have le : F k a ≤ μ k + b k:= by
          calc
            _ = ∑ w, p w * F k a:= by rw [← sum_mul,tot,one_mul]
            _ ≤ ∑ w, p w * (F k w+b k):= sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (h a w) (hp w)
            _ = _:= by simp only [μ,mul_add,sum_add_distrib,← sum_mul,tot,one_mul]
        linarith
    have delta (k a) : val (next a) k - val (i::r,x) k = F k a - μ k:= by
      simp only [val,next,smooth,F,μ,sub_sub_sub_cancel_right]
    refine ⟨next,?_,?_,?_,?_⟩
    · intro a
      simp only [valid,next,List.length_cons] at hz ⊢
      omega
    · intro k a
      rw [delta]
      have le : |F k a - μ k| ≤ 1:= (bounds k a).trans (by unfold b; split <;> norm_num)
      nlinarith [(abs_le.mp le).1,(abs_le.mp le).2]
    · intro k
      simp_rw [delta,mul_sub]
      rw [sum_sub_distrib,← sum_mul,tot,one_mul]
      exact sub_self _
    · intro k
      by_cases h : i ∈ B k
      · right
        intro a
        simp [rem,next,h]
      · left
        intro a
        have z:= bounds k a
        simp [b,h] at z
        refine ⟨sub_eq_zero.mp ((delta k a).trans z),?_⟩
        simp [rem,next,h]
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {A K V U : Type} [DecidableEq V] [Fintype A] [Fintype K]
lemma smoothSum (p : A → ℝ) (S : Finset U) (f : U → (V → A) → ℝ)
    (l : List V) (x : V → A) :
    smooth p (fun y => ∑ i ∈ S, f i y) l x = ∑ i ∈ S, smooth p (f i) l x:= by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [smooth,ih,mul_sum]
    rw [sum_comm]
lemma smoothTwo (p : A → ℝ) (tot : ∑ a, p a = 1) (i j : V) (ne : i ≠ j)
    (f g : A → ℝ) (l : List V) (x : V → A) :
    smooth p (fun y => f (y i)*g (y j)) l x =
      (if i ∈ l then (∑ a, p a * f a) else f (x i)) *
      (if j ∈ l then (∑ a, p a * g a) else g (x j)):= by
  induction l generalizing x with
  | nil => simp [smooth]
  | cons v l ih =>
    simp only [smooth,ih,List.mem_cons]
    by_cases h : i = v
    · subst v
      simp only [Function.update_self,Function.update_of_ne ne.symm,ne.symm,
        true_or,false_or,if_true]
      by_cases t : i ∈ l
      · simp only [t,if_true,← sum_mul,tot,one_mul]
      · simp only [t,if_false,← mul_assoc,← sum_mul]
    · by_cases e : j = v
      · subst v
        simp only [Function.update_self,Function.update_of_ne ne,ne,true_or,false_or,if_true]
        by_cases t : j ∈ l
        · simp only [t,if_true,← sum_mul,tot,one_mul]
        · simp only [t,if_false]
          simp_rw [mul_left_comm (p _) _ (g _)]
          rw [← mul_sum]
      · simp only [Function.update_of_ne h,Function.update_of_ne e,h,e,false_or,← sum_mul,tot,one_mul]
theorem testsOfPairs (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (S : K → Finset U) (i j : K → U → V) (f g : K → U → A → ℝ)
    (size : ∀ k, (S k).card ≤ n)
    (diff : ∀ k, ∀ z ∈ S k, i k z ≠ j k z)
    (unique : ∀ k v, ∀ y ∈ S k, ∀ z ∈ S k, (v = i k y ∨ v = j k y) →
      (v = i k z ∨ v = j k z) → y = z)
    (unit : ∀ k, ∀ z ∈ S k, ∀ a b, 0 ≤ f k z a*g k z b ∧ f k z a*g k z b ≤ 1)
    (x₀ : V → A) [Fintype V] (u : ℝ)
    (big : (Fintype.card K:ℝ)*(24*(n:ℝ))^3 < u^6) (hu : 0 ≤ u) :
    ∃ x : V → A, ∀ k, |(∑ z ∈ S k, f k z (x (i k z))*g k z (x (j k z))) -
      ∑ z ∈ S k, (∑ a, p a*f k z a)*(∑ a, p a*g k z a)| < u:= by
  let B:= fun k => ((S k).image (i k)) ∪ ((S k).image (j k))
  let F:= fun k z (x : V → A) => f k z (x (i k z))*g k z (x (j k z))
  let l:= (univ : Finset V).toList
  have card (k) : (l.filter fun v => v ∈ B k).length ≤ 2*n:= by
    have sz:= (card_union_le ((S k).image (i k)) ((S k).image (j k))).trans
      (Nat.add_le_add (card_image_le.trans (size k)) (card_image_le.trans (size k)))
    have nd : (l.filter fun v => v ∈ B k).Nodup:= (nodup_toList _).filter _
    rw [← List.toFinset_card_of_nodup nd,two_mul]
    apply le_trans _ sz
    apply card_le_card
    intro v hv
    simpa [l,B] using hv
  have osc (k v) (x y : V → A) (same : ∀ z, z ≠ v → x z = y z) :
      (∑ z ∈ S k, F k z x) ≤ (∑ z ∈ S k, F k z y) + if v ∈ B k then 1 else 0:= by
    let P:= fun z => v = i k z ∨ v = j k z
    have bound : ((S k).filter P).card ≤ 1:= by
      apply card_le_one.mpr
      intro a ha b hb
      exact unique k v _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have ub : (((S k).filter P).card:ℝ) ≤ if v ∈ B k then 1 else 0:= by
      split
      · exact_mod_cast bound
      · rename_i miss
        have empty : (S k).filter P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨mem,t⟩ := mem_filter.mp hz
          apply miss
          rcases t with h|h
          · exact mem_union_left _ (mem_image.mpr ⟨z,mem,h.symm⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨z,mem,h.symm⟩)
        simp [empty]
    apply le_trans _ (add_le_add_right ub _)
    rw [← sum_boole,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    by_cases h : P z
    · rw [if_pos h]
      exact (unit k z hz _ _).2.trans (le_add_of_nonneg_left (unit k z hz _ _).1)
    · have a:= same (i k z) (fun e => h (Or.inl e.symm))
      have b:= same (j k z) (fun e => h (Or.inr e.symm))
      rw [if_neg h,add_zero]; simp [F,a,b]
  obtain ⟨x,hx⟩ := selectLabels p hp tot (fun k x => ∑ z ∈ S k, F k z x) B l card osc x₀ u big hu
  refine ⟨x,fun k => ?_⟩
  have h:= hx k
  rw [smoothSum] at h
  have val (z) (hz : z ∈ S k) : smooth p (F k z) l x₀ =
      (∑ a, p a*f k z a)*(∑ a, p a*g k z a):= by
    unfold F
    rw [smoothTwo p tot _ _ (diff k z hz)]
    simp [l]
  rw [sum_congr rfl val] at h
  exact h
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
variable {A K : Type} [Fintype A] [Fintype K]
def cell (R : SimpleGraph (Fin n)) (i j : Fin n) :=
  R.neighborFinset i ∩ R.neighborFinset j
theorem colored (R : SimpleGraph (Fin n)) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (tot : ∑ i, p i = 1) (a₀ : A)
    (test : K → Fin n → Fin n → A → Prop) (rate : K → ℝ)
    (pr : ∀ k i j, i ≠ j → (∑ a, p a * (if test k i j a then (1:ℝ) else 0)) = rate k)
    (u : ℝ) (hu : 0 ≤ u)
    (big : (Fintype.card ((Fin n × Fin n) × (K × K)):ℝ)*(24*(n:ℝ))^3 < u^6) :
    ∃ x : E n → A, ∀ i j k t,
      let P:= fun z => test k i z (x s(i,z))
      let Q:= fun z => test t j z (x s(j,z))
      |(((cell R i j).filter fun z => P z ∧ (i = j ∨ Q z)).card:ℝ) -
        (cell R i j).card * rate k * (if i = j then 1 else rate t)| < u:= by
  let Idx:= (Fin n × Fin n) × (K × K)
  let S:= fun h : Idx => cell R h.1.1 h.1.2
  let I:= fun (h : Idx) (z : Fin n) => s(h.1.1,z)
  let J:= fun (h : Idx) (z : Fin n) => if h.1.1 = h.1.2 then s(z,z) else s(h.1.2,z)
  let f:= fun (h : Idx) (z : Fin n) (a : A) =>
    if test h.2.1 h.1.1 z a then (1:ℝ) else 0
  let g:= fun (h : Idx) (z : Fin n) (a : A) =>
    if h.1.1 = h.1.2 ∨ test h.2.2 h.1.2 z a then (1:ℝ) else 0
  have size (h : Idx) : (S h).card ≤ n:= by simpa using card_le_univ (S h)
  have sides (h : Idx) (z) (hz : z ∈ S h) : h.1.1 ≠ z ∧ h.1.2 ≠ z :=
    ⟨((R.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).ne,
     ((R.mem_neighborFinset _ _).mp (mem_inter.mp hz).2).ne⟩
  have diff (h : Idx) (z) (hz : z ∈ S h) : I h z ≠ J h z:= by
    obtain ⟨a,b⟩ := sides _ _ hz
    simp only [I,J]
    split <;> rw [Ne,Sym2.eq_iff] <;> tauto
  have unique (h : Idx) (v) (y) (hy : y ∈ S h) (z) (hz : z ∈ S h)
      (a : v = I h y ∨ v = J h y) (b : v = I h z ∨ v = J h z) : y = z:= by
    obtain ⟨c,d⟩ := sides _ _ hy
    obtain ⟨e,q⟩ := sides _ _ hz
    by_cases r : h.1.1 = h.1.2
    · simp only [I,J,if_pos r] at a b
      rcases a with rfl|rfl <;> simp only [Sym2.eq_iff] at b <;> grind
    · simp only [I,J,if_neg r] at a b
      rcases a with rfl|rfl <;> simp only [Sym2.eq_iff] at b <;> grind
  have unit (h : Idx) (z) (_ : z ∈ S h) (a b) :
      0 ≤ f h z a*g h z b ∧ f h z a*g h z b ≤ 1:= by
    unfold f g
    split <;> split <;> norm_num
  obtain ⟨x,hx⟩ := testsOfPairs p hp tot S I J f g size diff unique unit (fun _ => a₀) u big hu
  refine ⟨x,?_⟩
  intro i j k t P Q
  let h : Idx:= ((i,j),(k,t))
  have A₁ (z) (_ : z ∈ S h) :
      f h z (x (I h z))*g h z (x (J h z)) =
        if P z ∧ (i = j ∨ Q z) then (1:ℝ) else 0:= by
    by_cases hij : i = j
    · simp [f,g,I,h,P,hij]
    · simp [f,g,I,J,h,P,Q,hij,ite_and]; split_ifs <;> rfl
  have A₂ (z) (hz : z ∈ S h) : (∑ a, p a*f h z a)*(∑ a, p a*g h z a) =
      rate k * (if i = j then 1 else rate t):= by
    obtain ⟨a,b⟩ := sides _ _ hz
    have le : ∑ v, p v*f h z v = rate k:= pr k i z a
    rw [le]
    by_cases hij : i = j
    · simp [g,h,hij,tot]
    · simp only [g,h,hij,false_or,if_false]
      rw [pr t j z b]
  have result:= hx h
  rw [sum_congr rfl A₁,sum_congr rfl A₂,sum_boole,sum_const,nsmul_eq_mul,← mul_assoc] at result
  exact result
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
def weight (q : ℝ) (a : Fin 5) : ℝ :=
  if a = 0 then 1-q else if a ≤ 2 then 999*q/2000 else q/2000
def forward (i j : Fin n) (a : Fin 5) : Prop :=
  if i < j then a = 0 ∨ a = 1 ∨ a = 3 else a = 2 ∨ a = 4
def flag (t : Fin 6) (i j : Fin n) (a : Fin 5) : Prop :=
  if t = 0 then a ≠ 0 else
  if t = 1 then a = 0 else
  if t = 2 then a ≠ 0 ∧ forward i j a else
  if t = 3 then a ≠ 0 ∧ (forward i j a ∨ 3 ≤ a) else
  if t = 4 then forward i j a ∧ 3 ≤ a else forward j i a ∧ 3 ≤ a
def rate (q : ℝ) (t : Fin 6) : ℝ :=
  if t = 0 then q else if t = 1 then 1-q else if t = 2 then q/2 else
  if t = 3 then 1001*q/2000 else q/2000
lemma law (q : ℝ) (hq : 0 ≤ q) (top : q ≤ 1) :
    (∀ i, 0 ≤ weight q i) ∧ (∑ a, weight q a = 1) ∧
    ∀ (t : Fin 6) (i j : Fin n), i ≠ j →
      (∑ a, weight q a * (if flag t i j a then (1:ℝ) else 0)) = rate q t:= by
  refine ⟨?_,?_,?_⟩
  · intro i; unfold weight; split_ifs <;> linarith
  · simp [Fin.sum_univ_succ,weight]; ring
  · intro t i j ne
    rcases lt_or_gt_of_ne ne with h|h <;> fin_cases t <;>
      simp +decide [Fin.sum_univ_succ,flag,forward,weight,rate,h,not_lt.mpr h.le] <;> ring
def reserveEdges (R : SimpleGraph (Fin n)) (x : E n → Fin 5) :=
  R.edgeFinset.filter fun a => x a ≠ 0
def direction (x : E n → Fin 5) : Cap04.Rel n:= fun i j => forward i j (x s(i,j))
def widen (x : E n → Fin 5) : Cap04.Rel n:= fun i j => direction x i j ∨ 3 ≤ x s(i,j)
lemma tour (x : E n → Fin 5) : Tournament (direction x):= by
  intro i j ne
  unfold direction forward
  rw [show s(j,i) = s(i,j) from Sym2.eq_swap]
  split_ifs <;> omega
lemma pathFlags (R : SimpleGraph (Fin n)) (x : E n → Fin 5) (i j : Fin n) :
    ways (reserveEdges R x) (direction x) (widen x) i j =
      (cell R i j).filter fun z => flag 4 i z (x s(i,z)) ∧ flag 5 j z (x s(j,z)):= by
  ext z
  simp only [ways,reversible,mem_filter,out_iff,reserveEdges,mem_edgeFinset,mem_edgeSet,
    cell,mem_inter,mem_neighborFinset,flag,direction,widen]
  rw [show s(z,i) = s(i,z) from Sym2.eq_swap,show s(z,j) = s(j,z) from Sym2.eq_swap,
    show R.Adj z i = R.Adj i z from propext (adj_comm R _ _),
    show R.Adj z j = R.Adj j z from propext (adj_comm R _ _)]
  have h1 : R.Adj i z → (forward i z (x s(i,z)) ↔ ¬ forward z i (x s(i,z))):= by
    intro h
    simpa only [direction,show s(z,i) = s(i,z) from Sym2.eq_swap] using tour x i z h.ne
  have h2 : R.Adj j z → (forward z j (x s(j,z)) ↔ ¬ forward j z (x s(j,z))):= by
    intro h
    simpa only [direction,show s(z,j) = s(j,z) from Sym2.eq_swap] using tour x z j h.symm.ne
  simp +decide only [if_true,if_false]
  have h3 : 3 ≤ x s(i,z) → x s(i,z) ≠ 0:= by omega
  have h4 : 3 ≤ x s(j,z) → x s(j,z) ≠ 0:= by omega
  constructor
  · rintro ⟨⟨⟨⟨a,_⟩,f⟩,_,r⟩,⟨⟨b,_⟩,g⟩,_,s⟩
    exact ⟨⟨a,b⟩,⟨f,r.resolve_left ((h1 a).mp f)⟩,g,s.resolve_left ((h2 b).mp g)⟩
  · rintro ⟨⟨a,b⟩,⟨f,r⟩,g,s⟩
    exact ⟨⟨⟨⟨a,h3 r⟩,f⟩,⟨a,h3 r⟩,Or.inr r⟩,⟨⟨b,h4 s⟩,g⟩,⟨b,h4 s⟩,Or.inr s⟩
end Cap05
end
open Finset SimpleGraph Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap05
variable {n : ℕ}
set_option maxHeartbeats 1600000 in
theorem sample (R : SimpleGraph (Fin n)) (q u : ℝ) (hq : 0 ≤ q) (top : q ≤ 1)
    (hu : 0 ≤ u) (big : ((n:ℝ)*n*(6*6))*(24*n)^3 < u^6) :
    ∃ (G : Finset (E n)) (D W : Cap04.Rel n), G ⊆ R.edgeFinset ∧
    Tournament D ∧ (∀ i j, D i j → W i j) ∧
    (∀ i, |((near G i).card:ℝ)-R.degree i*q| < u ∧
      |((near (R.edgeFinset \ G) i).card:ℝ)-R.degree i*(1-q)| < u ∧
      |((out G D i).card:ℝ)-R.degree i*(q/2)| < u ∧
      |((out G W i).card:ℝ)-R.degree i*(1001*q/2000)| < u) ∧
    ∀ i j, i ≠ j →
      |((near G i ∩ near G j).card:ℝ)-(cell R i j).card*q*q| < u ∧
      |((near (R.edgeFinset \ G) i ∩ near (R.edgeFinset \ G) j).card:ℝ)-
        (cell R i j).card*(1-q)*(1-q)| < u ∧
      |((ways G D W i j).card:ℝ)-(cell R i j).card*(q/2000)*(q/2000)| < u:= by
  obtain ⟨hp,tot,pr⟩ := law (n:= n) q hq top
  obtain ⟨x,hx⟩ := colored R (weight q) hp tot 0 flag (rate q) pr u hu
    (by simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] using big)
  let G:= reserveEdges R x
  let P:= fun (k : Fin 6) (i z : Fin n) => flag k i z (x s(i,z))
  have diag (i : Fin n) (k : Fin 6) :
      |(((R.neighborFinset i).filter (P k i)).card:ℝ)-R.degree i * rate q k| < u:= by
    simpa only [P,cell,inter_self,eq_self_iff_true,true_or,and_true,if_true,mul_one,
      card_neighborFinset_eq_degree] using hx i i k k
  have single (i) : (R.neighborFinset i).filter (P 0 i) = near G i:= by
    ext z
    simp [P,flag,G,near,reserveEdges]
  have comp (i) : (R.neighborFinset i).filter (P 1 i) = near (R.edgeFinset \ G) i:= by
    ext z
    simp [P,flag,G,near,reserveEdges]
    tauto
  have pair (i j : Fin n) (ne : i ≠ j) (k : Fin 6) :
      |((((R.neighborFinset i).filter (P k i)) ∩
          ((R.neighborFinset j).filter (P k j))).card:ℝ)-
          (cell R i j).card * rate q k * rate q k| < u:= by
    have eq : (R.neighborFinset i).filter (P k i) ∩ (R.neighborFinset j).filter (P k j) =
        (cell R i j).filter fun z => P k i z ∧ P k j z:= by
      ext z
      simp only [cell,mem_filter,mem_inter]
      tauto
    rw [eq]
    simpa only [P,ne,false_or,if_false] using hx i j k k
  refine ⟨G,direction x,widen x,filter_subset _ _,tour x,fun _ _ h => Or.inl h,?_,?_⟩
  · intro i
    have a:= diag i 0
    have b:= diag i 1
    rw [single] at a
    rw [comp] at b
    have eq : (R.neighborFinset i).filter (P 2 i) = out G (direction x) i:= by
      ext z
      simp [P,flag,G,out,near,reserveEdges,direction,and_assoc]
    have eq' : (R.neighborFinset i).filter (P 3 i) = out G (widen x) i:= by
      ext z
      simp [P,flag,G,out,near,reserveEdges,direction,widen,and_assoc]
    have c:= diag i 2
    have d:= diag i 3
    rw [eq] at c
    rw [eq'] at d
    exact ⟨a,b,c,d⟩
  · intro i j ne
    have a:= pair i j ne 0
    have b:= pair i j ne 1
    rw [single,single] at a
    rw [comp,comp] at b
    refine ⟨a,b,?_⟩
    rw [pathFlags]
    simpa +decide [ne,rate] using hx i j 4 5
end Cap05
end
open Finset SimpleGraph Cap03 Cap04 Cap05
open scoped Classical
noncomputable section
namespace Cap06
variable {n k : ℕ} {K : Type} [Fintype K]
def energy (v : K → ℝ) (m : ℕ):= ∑ i, potential (v i) m
theorem barrier (v : K → ℝ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (low : energy v m < u^6) (i : K) : |v i| < u:= by
  have h : potential (v i) m < u^6 :=
    lt_of_le_of_lt (single_le_sum (f:= fun j => potential (v j) m)
      (fun j _ => by unfold potential; positivity) (mem_univ i)) low
  by_contra! hh
  apply h.not_ge
  calc
    u^6 = (u^2)^3:= by ring
    _ ≤ (|v i|^2)^3:= by gcongr
    _ ≤ _:= by
      rw [sq_abs]
      unfold potential
      gcongr
      exact le_add_of_nonneg_right (by positivity)
theorem signedStep (v w : K → ℝ) (m : ℕ)
    (small : ∀ i, (w i - v i)^2 ≤ 1)
    (price : ∑ i, slope (v i) m * (w i - v i) ≤ 0) :
    energy w m ≤ energy v (m+1):= by
  calc
    _ ≤ ∑ i, (potential (v i) (m+1) + slope (v i) m * (w i - v i)):= by
      apply sum_le_sum
      intro i _
      simpa using sixthStep (v i) (w i - v i) m (small i)
    _ ≤ _:= by rw [sum_add_distrib]; exact add_le_of_nonpos_right price
theorem adaptive {S : Type} (N : ℕ) (ok : ℕ → S → Prop) (val : ℕ → S → K → ℝ)
    (reach : ℕ → S → Prop) (z : S) (start : ok 0 z) (init : reach 0 z)
    (zero : ∀ i, val 0 z i = 0) (u : ℝ) (hu : 0 ≤ u)
    (big : (Fintype.card K : ℝ)*(12*N)^3 < u^6)
    (step : ∀ j < N, ∀ a, ok j a → reach j a → (∀ i, |val j a i| < u) →
      ∀ price : K → ℝ, ∃ b, ok (j+1) b ∧ reach (j+1) b ∧
        (∀ i, (val (j+1) b i - val j a i)^2 ≤ 1) ∧
        ∑ i, price i * (val (j+1) b i - val j a i) ≤ 0) :
    ∃ b, ok N b ∧ reach N b ∧ ∀ i, |val N b i| < u:= by
  have go (j : ℕ) (hj : j ≤ N) :
      ∃ a, ok j a ∧ reach j a ∧ energy (val j a) (N-j) < u^6:= by
    induction j with
    | zero => exact ⟨z,start,init,by simpa [energy,potential,zero] using big⟩
    | succ j ih =>
      obtain ⟨a,ha,ra,lo⟩ := ih (by omega)
      obtain ⟨b,hb,rb,bd,pr⟩ := step j (by omega) a ha ra (barrier _ _ hu lo)
        (fun i => slope (val j a i) (N-(j+1)))
      refine ⟨b,hb,rb,lt_of_le_of_lt (signedStep _ _ _ bd pr) ?_⟩
      rwa [show N-(j+1)+1 = N-j by omega]
  obtain ⟨a,h,r,l⟩ := go N le_rfl
  exact ⟨a,h,r,barrier _ _ hu l⟩
variable {I : Finset ℕ} {T : (l : ℕ) → SimpleGraph (Fin l)}
theorem oneCost {G : SimpleGraph (Fin k)} {A : Finset (Fin k)} {P : Fin k → Fin k}
    {f : Fin k → Fin n} (cut : Cut G A P) (inj : Set.InjOn f (↑(univ \ A) : Set (Fin k)))
    (tree : G.IsTree) (v : Fin n) :
    (edges G A f).card + A.card = k-1 ∧
    inc (edges G A f) v + (if v ∈ tags A P f then 1 else 0) =
      (∑ x ∈ univ \ A, if f x = v then G.degree x else 0) ∧
    inc (edges G A f) v ≤ G.maxDegree:= by
  obtain ⟨size,eq⟩ := local_count cut inj
  have tag : (tags A P f).card = A.card:= by
    apply card_image_of_injOn
    intro x hx y hy e
    exact cut.1 hx hy (inj (mem_sdiff.mpr ⟨mem_univ _,(cut.2 x hx).1⟩)
      (mem_sdiff.mpr ⟨mem_univ _,(cut.2 y hy).1⟩) e)
  rw [tag] at size
  have sz:= tree.card_edgeFinset
  rw [Fintype.card_fin] at sz
  have loc:= (eq v).trans (charge_eq _ _ _ _ cut inj v)
  refine ⟨by omega,loc,?_⟩
  let U:= (univ \ A).filter fun x => f x = v
  have few : U.card ≤ 1:= card_le_one.mpr (by
    intro x hx y hy
    exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  rw [← sum_filter] at loc
  have ub : ∑ x ∈ U, G.degree x ≤ G.maxDegree:= calc
    _ ≤ ∑ _ ∈ U, G.maxDegree:= sum_le_sum fun x _ => G.degree_le_maxDegree x
    _ = U.card * G.maxDegree:= by simp
    _ ≤ _:= by simpa using Nat.mul_le_mul_right G.maxDegree few
  exact (Nat.le_add_right _ _).trans (loc.le.trans ub)
omit [Fintype K] in
theorem account (J : Finset K) (B : K → Finset (E n)) (F : Finset (E n))
    (sep : (↑J : Set K).PairwiseDisjoint B) (sub : J.biUnion B ⊆ F) :
    let Q:= F \ J.biUnion B
    Q.card + (∑ x ∈ J, (B x).card) = F.card ∧
      ∀ i, (near Q i).card + (∑ x ∈ J, inc (B x) i) = (near F i).card:= by
  intro Q
  constructor
  · rw [← card_biUnion sep]; exact card_sdiff_add_card_eq_card sub
  intro i
  have eq : inc (J.biUnion B) i = ∑ x ∈ J, inc (B x) i:= by
    unfold inc
    rw [filter_biUnion,card_biUnion]
    intro x hx y hy ne
    exact (sep hx hy ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [near_card,near_card,← eq,← inc_union (show Disjoint Q (J.biUnion B) from sdiff_disjoint),
    show Q ∪ J.biUnion B = F from sdiff_union_of_subset sub]
theorem lossPair (F B : Finset (E n)) (i j : Fin n) (h : B ⊆ F) :
    let X:= near F i ∩ near F j
    let Y:= near B i ∩ near F j
    let Z:= near F i ∩ near B j
    (near (F \ B) i ∩ near (F \ B) j).card + Y.card + Z.card =
      X.card + (near B i ∩ near B j).card ∧
    X.card ≤ (near (F \ B) i ∩ near (F \ B) j).card + inc B i + inc B j:= by
  intro X Y Z
  have sub (x) : near B x ⊆ near F x:= fun _ hz => near_iff.mpr (h (near_iff.mp hz))
  have a : Y ∪ Z ⊆ X:= union_subset (inter_subset_inter (sub i) (Subset.refl _))
    (inter_subset_inter (Subset.refl _) (sub j))
  have b : Y ∩ Z = near B i ∩ near B j:= by
    ext z
    simp only [Y,Z,mem_inter]
    exact ⟨fun t => ⟨t.1.1,t.2.2⟩,fun t => ⟨⟨t.1,sub j t.2⟩,⟨sub i t.1,t.2⟩⟩⟩
  have c : near (F \ B) i ∩ near (F \ B) j = X \ (Y ∪ Z):= by
    ext z
    simp only [X,Y,Z,mem_inter,mem_union,mem_sdiff,near_iff]
    tauto
  have d:= card_sdiff_add_card_eq_card a
  have e:= card_union_add_card_inter Y Z
  rw [b] at e
  have u : Y.card ≤ inc B i:= (card_le_card inter_subset_left).trans_eq (near_card B i)
  have v : Z.card ≤ inc B j:= (card_le_card inter_subset_right).trans_eq (near_card B j)
  rw [c]
  omega
theorem realize (R : SimpleGraph (Fin n)) (F : Finset (E n)) (sub : F ⊆ R.edgeFinset) :
    ∃ G : SimpleGraph (Fin n), G.edgeFinset = F:= by
  obtain ⟨G,eq⟩ : ∃ G : SimpleGraph (Fin n), G = fromEdgeSet (↑F : Set (E n)):= ⟨_,rfl⟩
  refine ⟨G,?_⟩
  ext z
  induction z using Sym2.inductionOn with
  | _ x y =>
    rw [mem_edgeFinset,mem_edgeSet,eq,fromEdgeSet_adj]
    exact ⟨fun h => h.1,fun h => ⟨h,((R.mem_edgeSet).mp (mem_edgeFinset.mp (sub h))).ne⟩⟩
theorem nbr (R : SimpleGraph (Fin n)) (i : Fin n) :
    near R.edgeFinset i = R.neighborFinset i:= by ext; simp
theorem shift {a y v θ w t : ℝ} (hy : |y-v| ≤ t) (hx : |a-y*θ| < t)
    (h : 0 ≤ θ) (l : θ ≤ 1) (e : v*θ = w) : |a-w| < 2*t:= by
  rw [← e,show a-v*θ = a-y*θ+(y-v)*θ by ring]
  have hb : |(y-v)*θ| ≤ t:= by
    rw [abs_mul,abs_of_nonneg h]
    exact (mul_le_of_le_one_right (abs_nonneg _) l).trans hy
  exact (abs_add_le _ _).trans_lt (by linarith)
theorem threshold {lam : ℝ} (hl : 0 < lam) (hn : (0:ℝ) < n)
    (big : 36*24^3*64/lam^6 < (n:ℝ)) :
    ((n:ℝ)*n*(6*6))*(24*n)^3 < (lam*n/2)^6:= by
  have g:= (div_lt_iff₀ (by positivity : 0 < lam^6)).mp big
  linarith only [mul_lt_mul_of_pos_right g (show (0:ℝ) < (n:ℝ)^5 by positivity)]
set_option maxHeartbeats 1800000 in
theorem splitHost (R : SimpleGraph (Fin n)) {p h lam : ℝ}
    (hp : 0 < p) (hh : 0 ≤ h) (top : h ≤ p) (hl : 0 < lam) (hn : (0:ℝ) < n)
    (big : 36*24^3*64/lam^6 < (n:ℝ))
    (deg : ∀ i, |(R.degree i:ℝ) - p*n| ≤ lam*n/2)
    (co : ∀ i j, i ≠ j → |((cell R i j).card:ℝ) - p^2*n| ≤ lam*n/2) :
    ∃ (G : SimpleGraph (Fin n)) (D W : Cap04.Rel n),
    G.edgeFinset ⊆ R.edgeFinset ∧ Tournament D ∧ (∀ i j, D i j → W i j) ∧
    (∀ i, |(G.degree i:ℝ)-h*n| < lam*n ∧
      |((near (R.edgeFinset \ G.edgeFinset) i).card:ℝ)-(p-h)*n| < lam*n ∧
      |((out G.edgeFinset D i).card:ℝ)-h*n/2| < lam*n ∧
      |((out G.edgeFinset W i).card:ℝ)-1001*h*n/2000| < lam*n) ∧
    ∀ i j, i ≠ j →
      |((cell G i j).card:ℝ)-h^2*n| < lam*n ∧
      |((near (R.edgeFinset \ G.edgeFinset) i ∩ near (R.edgeFinset \ G.edgeFinset) j).card:ℝ)-(p-h)^2*n| < lam*n ∧
      |((ways G.edgeFinset D W i j).card:ℝ)-h^2*n/4000000| < lam*n:= by
  let q:= h / p
  have lo : 0 ≤ q:= div_nonneg hh hp.le
  have hi : q ≤ 1:= (div_le_one hp).mpr top
  have pq : p*q = h:= mul_div_cancel₀ _ hp.ne'
  obtain ⟨F,D,W,sub,dir,wide,d,c⟩ := sample R q (lam*n/2) lo hi (by positivity)
    (threshold hl hn big)
  obtain ⟨G,gf⟩ : ∃ G : SimpleGraph (Fin n), G.edgeFinset = F :=
    realize R F sub
  have half : lam*n = 2*(lam*n/2):= by ring
  refine ⟨G,D,W,by rw [gf]; exact sub,dir,wide,?_,?_⟩
  · intro i
    obtain ⟨a,b,f,g⟩ := d i
    rw [← gf,nbr,card_neighborFinset_eq_degree] at a
    rw [gf,half]
    refine ⟨shift (deg i) a lo hi ?_,shift (deg i) b (by linarith only [lo,hi]) (by linarith only [lo,hi]) ?_,
      shift (deg i) f (by linarith only [lo,hi]) (by linarith only [lo,hi]) ?_,
      shift (deg i) g (by linarith only [lo,hi]) (by linarith only [lo,hi]) ?_⟩ <;> rw [← pq] <;> ring
  · intro i j ne
    obtain ⟨a,b,f⟩ := c i j ne
    rw [← gf,nbr,nbr,mul_assoc] at a
    rw [mul_assoc] at b f
    have hq : 0 ≤ 1-q:= by linarith
    rw [gf,half]
    refine ⟨shift (co i j ne) a (by positivity) (by nlinarith only [lo,hi,sq_nonneg q]) ?_,
      shift (co i j ne) b (by positivity) (by nlinarith only [lo,hi,sq_nonneg q]) ?_,
      shift (co i j ne) f (by positivity) (by nlinarith only [lo,hi,sq_nonneg q]) ?_⟩ <;> rw [← pq] <;> ring
theorem calibrate {G : SimpleGraph (Fin n)} {D W : Cap04.Rel n}
    {x lam : ℝ} {a : ℕ} (hx : x*n ≤ a) (xs : 200000000*(6250*x+lam) ≤ 1)
    (hl : lam ≤ x) (path : lam ≤ (6250*x)^2/10000000000)
    (size : 1 ≤ (6250*x)^2/10000000000*n)
    (deg : ∀ i, |(G.degree i:ℝ)-6250*x*n| < lam*n)
    (dr : ∀ i, |((out G.edgeFinset D i).card:ℝ)-6250*x*n/2| < lam*n)
    (wr : ∀ i, |((out G.edgeFinset W i).card:ℝ)-1001*(6250*x)*n/2000| < lam*n)
    (pr : ∀ i j, i ≠ j →
      |((ways G.edgeFinset D W i j).card:ℝ)-(6250*x)^2*n/4000000| < lam*n) :
    let t:= ⌈(6250*x)^2/10000000000*n⌉₊
    (∀ i, |((out G.edgeFinset D i).card:ℝ)-3125*x*n| ≤ lam*n) ∧
    (∀ i, (out G.edgeFinset W i).card ≤ 3130*a) ∧
    (∀ i, 200000000*(near G.edgeFinset i).card ≤ n) ∧
    ∀ i j, i ≠ j → 2*t+4*t ≤ (ways G.edgeFinset D W i j).card:= by
  intro t
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i j ne => ?_⟩
  · rw [show 3125*x*n = 6250*x*n/2 by ring]
    exact (dr i).le
  · apply Nat.cast_le (α:= ℝ) |>.mp
    push_cast
    linarith only [(abs_lt.mp (wr i)).2,mul_le_mul_of_nonneg_right hl
      (Nat.cast_nonneg (α:= ℝ) n),hx,Nat.cast_nonneg (α:= ℝ) a]
  · rw [nbr,card_neighborFinset_eq_degree]
    apply Nat.cast_le (α:= ℝ) |>.mp
    push_cast
    linarith only [(abs_lt.mp (deg i)).2,mul_le_mul_of_nonneg_right xs (Nat.cast_nonneg (α:= ℝ) n)]
  · have lt : (t:ℝ) < (6250*x)^2/10000000000*n+1 :=
      Nat.ceil_lt_add_one (by positivity)
    apply Nat.cast_le (α:= ℝ) |>.mp
    push_cast
    linarith only [(abs_lt.mp (pr i j ne)).1,lt,size,
      mul_le_mul_of_nonneg_right path (Nat.cast_nonneg (α:= ℝ) n)]
theorem degreeTest (R : SimpleGraph (Fin n)) {p η : ℝ} (hn : (0:ℝ) < n)
    (hp : 0 ≤ p) (ht : p ≤ 1) (he : 0 ≤ η)
    (deg : ∀ i, |(R.degree i:ℝ)-p*n| ≤ η)
    (co : ∀ i j, i ≠ j → ((cell R i j).card:ℝ) ≤ p^2*n+η) :
    PairTest (fun i => R.neighborFinset i) univ (3*η):= by
  intro i _ j _ ne
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
  have a:= mul_le_mul_of_nonneg_right (abs_le.mp (deg i)).1 (Nat.cast_nonneg (α:= ℝ) (R.degree j))
  have b:= mul_le_mul_of_nonneg_left (abs_le.mp (deg j)).1 hp
  have c : (R.degree j:ℝ) ≤ n:= by
    rw [← card_neighborFinset_eq_degree]
    exact_mod_cast (show (R.neighborFinset j).card ≤ n by simpa using card_le_univ (R.neighborFinset j))
  have q : p^2*n - 2*η ≤ (R.degree i:ℝ) * R.degree j / n:= by
    rw [le_div_iff₀ hn]
    linarith only [a,mul_le_mul_of_nonneg_right b hn.le,mul_le_mul_of_nonneg_left c he,
      mul_le_mul_of_nonneg_right ht (mul_nonneg he hn.le)]
  exact (co i j ne).trans (by linarith only [q])
theorem exceptions (R : SimpleGraph (Fin n)) {p η : ℝ}
    (hn : 0 < n) (hp : 0 ≤ p) (top : p ≤ 1) (he : 0 ≤ η)
    (deg : ∀ i, |(R.degree i:ℝ)-p*n| ≤ η)
    (co : ∀ i j, i ≠ j → ((cell R i j).card:ℝ) ≤ p^2*n+η)
    {b r : ℕ} {u : ℝ} (hu : 0 < u)
    (gap : 2*η + u + r ≤ p*n/2)
    (space : (n:ℝ)*(n+n*(3*η)) ≤ b*u^2)
    (U : Finset (Fin n)) (half : 2*U.card ≤ n) : (bad R U r).card ≤ b:= by
  have pos : (0:ℝ) < n:= by exact_mod_cast hn
  have test:= degreeTest R pos hp top he deg co
  have sz : 2*(U.card:ℝ) ≤ n:= by exact_mod_cast half
  have a : (U.card:ℝ) ≤ n:= by linarith
  have lim : avg (fun i => R.neighborFinset i) U ≤ p*n/2+η:= by
    calc
      _ ≤ ∑ _x ∈ U, (p*n+η)/n:= by
        apply sum_le_sum
        intro i _
        rw [card_neighborFinset_eq_degree]
        exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (deg i)).2]) pos.le
      _ ≤ _:= by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ pos]
        linarith only [mul_le_mul_of_nonneg_right a he,
          mul_le_mul_of_nonneg_right sz (mul_nonneg hp pos.le)]
  have h:= bounded_bad R U hn (show 0 ≤ 3*η by positivity) hu.le r test
    (fun i => by linarith only [lim,gap,(abs_le.mp (deg i)).1])
  have t : ((bad R U r).card:ℝ)*u^2 ≤ b*u^2 :=
    h.trans (le_trans (by gcongr : (U.card:ℝ)*(n+U.card*(3*η)) ≤ (n:ℝ)*(n+n*(3*η))) space)
  exact_mod_cast (le_of_mul_le_mul_right t (sq_pos_of_pos hu))
end Cap06
end
open Finset SimpleGraph Cap03 Cap04 Cap05
open scoped Classical
noncomputable section
namespace Cap06
variable {n : ℕ}
end Cap06
end
open Finset
namespace Cap06
theorem tailBudget {n : ℕ} {ν : ℝ} (hn : 100 ≤ n) (hv : 100 ≤ ν*n)
    (L : Finset ℕ) (size : L.card = ⌊ν*n⌋₊)
    (range : ∀ k ∈ L, (n+3)/4 ≤ k ∧ k ≤ n/2) :
    ν*n^2/5 ≤ ∑ k ∈ L, ((k-1:ℕ):ℝ) ∧
    2*(∑ k ∈ L, ((k-1:ℕ):ℝ)) ≤ ν*n^2:= by
  have hn' : (100:ℝ) ≤ n:= by exact_mod_cast hn
  have pn : (0:ℝ) ≤ n:= Nat.cast_nonneg _
  have lo : 99/100*(ν*n) ≤ (L.card:ℝ):= by
    rw [size]
    linarith [Nat.lt_floor_add_one (ν*n)]
  have hi : (L.card:ℝ) ≤ ν*n:= by rw [size]; exact Nat.floor_le (by linarith)
  have a : ∑ _k ∈ L, (24/100:ℝ)*n ≤ ∑ k ∈ L, ((k-1:ℕ):ℝ):= by
    apply sum_le_sum
    intro k hk
    obtain ⟨u,_⟩ := range k hk
    have aux : (n:ℝ) ≤ 4*↑(k-1:ℕ)+4:= by
      exact_mod_cast (show n ≤ 4*(k-1)+4 by omega)
    linarith
  have b : (∑ k ∈ L, ((k-1:ℕ):ℝ)) ≤ ∑ _k ∈ L, (n:ℝ)/2:= by
    apply sum_le_sum
    intro k hk
    obtain ⟨_,u⟩ := range k hk
    have aux : (2:ℝ)*↑(k-1:ℕ) ≤ n:= by exact_mod_cast (show 2*(k-1) ≤ n by omega)
    linarith
  simp only [sum_const,nsmul_eq_mul] at a b
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_right lo pn,mul_le_mul_of_nonneg_right hv pn,pn]
  · linarith only [b,mul_le_mul_of_nonneg_right hi pn]
theorem markBudget {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (tx : x ≤ 1)
    (a j : ℕ) (ha : a = ⌊x*n⌋₊+1) (hj : j = n/32) :
    let M:= (100000:ℝ)*a*j
    6250*x*n^2 - 200000*n ≤ 2*M ∧ 2*M ≤ 6250*x*n^2+6250*n:= by
  intro M
  have pn : (0:ℝ) ≤ n:= Nat.cast_nonneg _
  have px:= mul_nonneg hx pn
  have ax : x*n ≤ (a:ℝ):= by rw [ha,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have ay : (a:ℝ) ≤ x*n+1:= by
    rw [ha,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le px) _
  have jx : (n:ℝ) ≤ 32*(j:ℝ)+32:= by exact_mod_cast (show n ≤ 32*j+32 by omega)
  have jy : (32:ℝ)*j ≤ n:= by exact_mod_cast (show 32*j ≤ n by omega)
  have pj : (0:ℝ) ≤ j:= Nat.cast_nonneg _
  dsimp [M]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ax pj,mul_le_mul_of_nonneg_right jx px,
      mul_le_mul_of_nonneg_right tx pn]
  · linarith only [mul_le_mul_of_nonneg_right ay pj,mul_le_mul_of_nonneg_right jy px,jy]
end Cap06
open Finset SimpleGraph Cap03 Cap04 Cap05 Cap06
open scoped Classical
noncomputable section
namespace Cap07
variable {n k : ℕ} {K : Type} [Fintype K]
theorem absorb {E Z E' Z' q A B u d : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hdU : d*u ≤ A) (hz : |Z| ≤ u)
    (old : |E-d*Z| ≤ A)
    (step : |E' - q*E - d*(Z'-Z)| ≤ B) : |E'-d*Z'| ≤ A+B:= by
  have hu : |d*Z| ≤ A:= by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left hz hd).trans hdU
  have a:= mul_le_mul_of_nonneg_left (abs_le.mp old).1 hq.1
  have b:= mul_le_mul_of_nonneg_left (abs_le.mp old).2 hq.1
  have c:= mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (sub_nonneg.mpr hq.2)
  have e:= mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (sub_nonneg.mpr hq.2)
  rw [abs_le] at step ⊢
  constructor <;> linarith
theorem track {S : Type} (N : ℕ) (ok : ℕ → S → Prop) (E P : ℕ → S → K → ℝ)
    (A : ℕ → ℝ) (z : S) (start : ok 0 z) (u d : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (big : (Fintype.card K : ℝ)*(12*N)^3 < u^6)
    (init : ∀ i, |E 0 z i| ≤ A 0 + P 0 z i)
    (floorA : ∀ j ≤ N, ∀ a, ok j a → ∀ i, d*u ≤ A j + P j a i)
    (step : ∀ j < N, ∀ a, ok j a → (∀ i, |E j a i| ≤ A j + P j a i + d*u) →
      ∀ price : K → ℝ, ∃ b, ∃ x : K → ℝ, ok (j+1) b ∧
        (∀ i, (x i)^2 ≤ 1) ∧ (∑ i, price i * x i ≤ 0) ∧
        ∀ i, ∃ q ∈ Set.Icc (0:ℝ) 1,
          |E (j+1) b i-q*E j a i-d*x i| ≤
            A (j+1)+P (j+1) b i-(A j+P j a i)) :
    ∃ b, ok N b ∧ ∀ i, |E N b i| ≤ A N + P N b i + d*u:= by
  let good (j : ℕ) (a : S × (K → ℝ)):= ok j a.1
  let reach (j : ℕ) (a : S × (K → ℝ)) :=
    ∀ i, |E j a.1 i-d*a.2 i| ≤ A j+P j a.1 i
  have close (j) (a : S × (K → ℝ)) (r : reach j a) (b : ∀ i, |a.2 i| < u) (i) :
      |E j a.1 i| ≤ A j + P j a.1 i + d*u:= by
    have m:= mul_le_mul_of_nonneg_left (b i).le hd
    rw [← abs_of_nonneg hd,← abs_mul,abs_of_nonneg hd] at m
    have tr:= abs_sub_le (E j a.1 i) (d*a.2 i) 0
    rw [sub_zero,sub_zero] at tr
    exact tr.trans (add_le_add (r i) m)
  have beginR : reach 0 (z,fun _ => 0):= by
    intro i
    simpa using init i
  have move (j) (hj : j < N) (a : S × (K → ℝ)) (o : good j a) (r : reach j a)
      (b : ∀ i, |a.2 i| < u) (price : K → ℝ) :
      ∃ c : S × (K → ℝ), good (j+1) c ∧ reach (j+1) c ∧
        (∀ i, (c.2 i-a.2 i)^2 ≤ 1) ∧ ∑ i, price i*(c.2 i-a.2 i) ≤ 0:= by
    obtain ⟨s,x,os,xs,pr,dev⟩ := step j hj a.1 o (close j a r b) price
    refine ⟨(s,fun i => a.2 i+x i),os,?_,by simpa using xs,by simpa using pr⟩
    intro i
    obtain ⟨q,hq,h⟩ := dev i
    have aux:= absorb (Z' := a.2 i+x i) hq hd (floorA j hj.le a.1 o i) (b i).le
      (r i) (E' := E (j+1) s i) (B:= A (j+1)+P (j+1) s i-(A j+P j a.1 i))
      (by rwa [add_sub_cancel_left])
    dsimp
    linarith only [aux]
  obtain ⟨a,o,r,b⟩ := adaptive N good (fun _ a => a.2) reach (z,fun _ => 0)
    start beginR (fun _ => rfl) u hu big move
  exact ⟨a.1,o,close N a r b⟩
structure Draw (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
def mean (g : Ω → ℝ):= ∑ a, μ.w a * g a
theorem const (r : ℝ) : μ.mean (fun _ => r) = r:= by
  rw [mean,← sum_mul,μ.total,one_mul]
theorem mono {f g : Ω → ℝ} (h : ∀ a, 0 < μ.w a → f a ≤ g a) : μ.mean f ≤ μ.mean g:= by
  apply sum_le_sum
  intro a _
  rcases (μ.nn a).eq_or_lt with z|p
  · simp [← z]
  exact mul_le_mul_of_nonneg_left (h a p) p.le
theorem pick (f : Ω → ℝ) :
    ∃ a, 0 < μ.w a ∧ f a ≤ μ.mean f:= by
  by_contra! h
  obtain ⟨x,hx⟩ : ∃ x, 0 < μ.w x:= by
    by_contra! no
    have bad:= sum_nonpos (s:= univ) (fun i _ => no i)
    rw [μ.total] at bad
    norm_num at bad
  have bad : μ.mean (fun _ => μ.mean f) < μ.mean f:= by
    apply sum_lt_sum
    · intro i _
      rcases (μ.nn i).eq_or_lt with z|p
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (h i p).le p.le
    · exact ⟨x,mem_univ x,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rw [μ.const] at bad
  exact (lt_irrefl _ bad)
theorem choose (g : K → Ω → ℝ) (price : K → ℝ) (d : ℝ) (hd : 0 < d)
    (osc : ∀ i a b, 0 < μ.w a → 0 < μ.w b → g i a - g i b ≤ d) :
    ∃ a, 0 < μ.w a ∧ ∃ x : K → ℝ, (∀ i, (x i)^2 ≤ 1) ∧
      (∑ i, price i * x i ≤ 0) ∧ ∀ i, d*x i = g i a - μ.mean (g i):= by
  let c:= fun i a => (g i a - μ.mean (g i))/d
  have zero (i) : μ.mean (c i) = 0:= by
    unfold mean c
    simp only [← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,μ.total,one_mul]
    rw [← show μ.mean (g i) = ∑ a, μ.w a * g i a from rfl,sub_self,zero_div]
  obtain ⟨a,ha,pr⟩ := μ.pick (fun a => ∑ i, price i*c i a)
  refine ⟨a,ha,fun i => c i a,?_,?_,fun i => mul_div_cancel₀ _ hd.ne'⟩
  · intro i
    have lo : g i a-d ≤ μ.mean (g i):= by
      rw [← μ.const (g i a-d)]
      exact μ.mono fun b hb => by linarith [osc i a b ha hb]
    have hi : μ.mean (g i) ≤ g i a+d:= by
      rw [← μ.const (g i a+d)]
      exact μ.mono fun b hb => by linarith [osc i b a hb ha]
    have p : |c i a| ≤ 1:= by
      rw [abs_le]
      exact ⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith)⟩
    nlinarith [sq_abs (c i a),abs_nonneg (c i a)]
  · refine pr.trans ?_
    unfold mean
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm (μ.w _) (price _),← mul_sum]
    change ∑ i, price i * μ.mean (c i) ≤ 0
    simp [zero]
end Draw
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
def edge (B : Ω → Finset (E n)) (i j : Fin n) (a : Ω) : ℝ :=
  if s(i,j) ∈ B a then 1 else 0
def hits (B : Ω → Finset (E n)) (i : Fin n) (U : Finset (Fin n)) (a : Ω) : ℝ :=
  ((near (B a) i ∩ U).card:ℝ)
theorem star (F : Finset (E n)) (B : Ω → Finset (E n)) (i : Fin n) (U : Finset (Fin n))
    {θ δ : ℝ} (hd : 0 ≤ δ)
    (sub : ∀ a, B a ⊆ F)
    (bias : ∀ j, s(i,j) ∈ F → |μ.mean (edge B i j)-θ| ≤ δ) :
    |μ.mean (hits B i U)-θ*(near F i ∩ U).card| ≤ n*δ:= by
  let C:= near F i ∩ U
  have e (a) : hits B i U a = ∑ j ∈ C, edge B i j a:= by
    unfold hits edge
    rw [sum_boole]
    have eq : C.filter (fun j => s(i,j) ∈ B a) = near (B a) i ∩ U:= by
      ext j
      simp only [C,mem_filter,mem_inter,near_iff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub a h.1,h.2⟩,h.1⟩⟩
    rw [eq]
  have h : μ.mean (hits B i U) - θ*C.card = ∑ j ∈ C, (μ.mean (edge B i j)-θ):= by
    simp only [mean,e,mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [sum_comm,mul_comm θ]
  rw [h]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ C, δ:= sum_le_sum fun j hj => bias j (near_iff.mp (mem_inter.mp hj).1)
    _ ≤ _:= by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show C.card ≤ n by
        simpa using card_le_univ C)) hd
def both (B : Ω → Finset (E n)) (F : Finset (E n)) (i j : Fin n) (a : Ω) :=
  hits B i (near F j) a + hits B j (near F i) a
theorem pairMean (F : Finset (E n)) (B : Ω → Finset (E n)) (i j : Fin n)
    {θ δ : ℝ} (hd : 0 ≤ δ) (sub : ∀ a, B a ⊆ F)
    (bias : ∀ i j, s(i,j) ∈ F → |μ.mean (edge B i j)-θ| ≤ δ) :
    |μ.mean (both B F i j)-2*θ*(near F i ∩ near F j).card| ≤ 2*n*δ:= by
  have a:= μ.star F B i (near F j) hd sub (bias i)
  have b:= μ.star F B j (near F i) hd sub (bias j)
  rw [inter_comm (near F j)] at b
  have h : μ.mean (both B F i j) = μ.mean (hits B i (near F j))+μ.mean (hits B j (near F i)):= by
    simp only [mean,both,mul_add,sum_add_distrib]
  rw [h,abs_le]
  rw [abs_le] at a b
  constructor <;> linarith
def common (F : Finset (E n)) (i j : Fin n) : ℝ:= (near F i ∩ near F j).card
end Draw
theorem trackDraw {S Ω : Type} [Fintype Ω] (N : ℕ) (ok : ℕ → S → Prop)
    (E P : ℕ → S → K → ℝ) (A : ℕ → ℝ) (z : S) (u d : ℝ)
    (start : ok 0 z) (hu : 0 ≤ u) (hd : 0 < d)
    (big : (Fintype.card K : ℝ)*(12*N)^3 < u^6)
    (init : ∀ i, |E 0 z i| ≤ A 0 + P 0 z i)
    (floorA : ∀ j ≤ N, ∀ a, ok j a → ∀ i, d*u ≤ A j + P j a i)
    (step : ∀ j < N, ∀ a, ok j a → (∀ i, |E j a i| ≤ A j + P j a i + d*u) →
      ∃ (μ : Draw Ω) (next : Ω → S) (f : K → Ω → ℝ),
        (∀ i x y, 0 < μ.w x → 0 < μ.w y → f i x - f i y ≤ d) ∧
        ∀ x, 0 < μ.w x → ok (j+1) (next x) ∧
        ∀ i, ∃ q ∈ Set.Icc (0:ℝ) 1,
          |E (j+1) (next x) i-q*E j a i-(f i x-μ.mean (f i))| ≤
            A (j+1)+P (j+1) (next x) i-(A j+P j a i)) :
    ∃ b, ok N b ∧ ∀ i, |E N b i| ≤ A N + P N b i + d*u:= by
  apply track N ok E P A z start u d hu hd.le big init floorA
  intro j hj a oa ha price
  obtain ⟨μ,next,f,osc,legal⟩ := step j hj a oa ha
  obtain ⟨y,hy,x,xs,pr,ctr⟩ := μ.choose f price d hd osc
  refine ⟨next y,x,(legal y hy).1,xs,pr,fun i => ?_⟩
  rw [ctr i]
  exact (legal y hy).2 i
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
theorem restrictBias (U : Finset Ω) (f : Ω → ℝ) {r δ a b : ℝ}
    (pos : 0 < ∑ x ∈ U, μ.w x) (mass : (∑ x ∈ univ \ U, μ.w x) ≤ a)
    (bias : |μ.mean f - r| ≤ δ)
    (lost : |∑ x ∈ univ \ U, μ.w x*f x| ≤ b) :
    |(∑ x ∈ U, μ.w x*f x)/(∑ x ∈ U, μ.w x) - r| ≤
      (δ+b+|r| * a)/(∑ x ∈ U, μ.w x):= by
  have h:= sum_sdiff (f:= μ.w) (subset_univ U)
  rw [μ.total] at h
  have t:= sum_sdiff (f:= fun x => μ.w x*f x) (subset_univ U)
  have nn : 0 ≤ ∑ x ∈ univ \ U, μ.w x:= sum_nonneg fun x _ => μ.nn x
  have c:= mul_le_mul_of_nonneg_left mass (abs_nonneg r)
  rw [← abs_of_nonneg nn,← abs_mul] at c
  rw [div_sub' pos.ne',abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  unfold mean at bias
  rw [abs_le] at bias lost c ⊢
  constructor <;> linarith only [bias,lost,c,t,congrArg (fun z => r*z) h]
end Draw
theorem densityFloor {n : ℕ} {F ν : ℝ} (hn : 2 ≤ n) (hν : 0 ≤ ν)
    (hF : ν*n^2/10 ≤ F) : ν/5 ≤ F/(n.choose 2:ℝ):= by
  have pos : (0:ℝ) < n.choose 2:= by exact_mod_cast Nat.choose_pos hn
  have card : 2*(n.choose 2:ℝ) ≤ (n:ℝ)^2:= by
    have c:= Nat.choose_two_right n
    have le : 2*n.choose 2 ≤ n^2:= by
      rw [c,sq]
      have : n*(n-1) ≤ n*n:= Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    exact_mod_cast le
  rw [le_div_iff₀ pos]
  linarith only [hF,mul_le_mul_of_nonneg_left card hν]
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
end Draw
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
theorem clip (U : Finset Ω) (f : Ω → ℝ) {r δ a d : ℝ}
    (ha : a < 1) (hd : 0 ≤ d) (hr : |r| ≤ d)
    (mass : (∑ x ∈ univ \ U, μ.w x) ≤ a) (bias : |μ.mean f-r| ≤ δ)
    (cap : ∀ x, |f x| ≤ d) :
    |(∑ x ∈ U, μ.w x*f x)/(∑ x ∈ U, μ.w x) - r| ≤
      (δ+2*d*a)/(1-a):= by
  have h:= sum_sdiff (f:= μ.w) (subset_univ U)
  rw [μ.total] at h
  have lo : 1-a ≤ ∑ x ∈ U, μ.w x:= by linarith
  have nonneg:= sum_nonneg (s:= univ \ U) (fun x _ => μ.nn x)
  have pa : 0 ≤ a:= nonneg.trans mass
  have lost : |∑ x ∈ univ \ U, μ.w x*f x| ≤ d*a:= by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left mass hd)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (μ.nn _),mul_comm d]
    exact mul_le_mul_of_nonneg_left (cap x) (μ.nn x)
  have p:= sub_pos.mpr ha
  apply (μ.restrictBias U f (p.trans_le lo) mass bias lost).trans
  apply div_le_div₀ _ _ p lo
  · have : 0 ≤ δ:= (abs_nonneg _).trans bias
    positivity
  · linarith [mul_le_mul_of_nonneg_right hr pa]
end Draw
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
end Draw
namespace Draw
variable {Ω : Type} [Fintype Ω] (μ : Draw Ω)
def dropPair (F : Finset (E n)) (B : Ω → Finset (E n)) (i j : Fin n) (a : Ω) :=
  both B F i j a - common (B a) i j
omit [Fintype Ω] in
theorem dropRange (F : Finset (E n)) (B : Ω → Finset (E n)) (i j : Fin n) (a : Ω)
    {d : ℕ} (sub : B a ⊆ F) (hd : ∀ v, inc (B a) v ≤ d) :
    dropPair F B i j a ∈ Set.Icc (0:ℝ) (2*d) ∧
      common (F \ B a) i j = common F i j - dropPair F B i j a:= by
  have e : common (F \ B a) i j + both B F i j a = common F i j + common (B a) i j:= by
    unfold common both hits
    rw [inter_comm (near (B a) j),← add_assoc]
    exact_mod_cast (lossPair F (B a) i j (sub)).1
  have lo : common (F \ B a) i j ≤ common F i j:= by
    unfold common
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    simp only [mem_inter,near_iff,mem_sdiff] at hv ⊢
    exact ⟨hv.1.1,hv.2.1⟩
  have hi : common F i j ≤ common (F \ B a) i j + d + d:= by
    unfold common
    exact_mod_cast ((lossPair F (B a) i j sub).2.trans
      (Nat.add_le_add (Nat.add_le_add_left (hd i) _) (hd j)))
  unfold dropPair
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
theorem actualMean (F : Finset (E n)) (B : Ω → Finset (E n)) (i j : Fin n)
    {θ δ c : ℝ} (hd : 0 ≤ δ) (sub : ∀ a, B a ⊆ F)
    (bias : ∀ i j, s(i,j) ∈ F → |μ.mean (edge B i j)-θ| ≤ δ)
    (joint : μ.mean (fun a => common (B a) i j) ≤ c) :
    |μ.mean (dropPair F B i j)-2*θ*common F i j| ≤ 2*n*δ+c:= by
  have e : μ.mean (dropPair F B i j) =
      μ.mean (both B F i j) - μ.mean (fun a => common (B a) i j):= by
    simp only [mean,dropPair,mul_sub,sum_sub_distrib]
  have pos : 0 ≤ μ.mean (fun a => common (B a) i j) :=
    sum_nonneg fun a _ => mul_nonneg (μ.nn a) (Nat.cast_nonneg _)
  have h:= μ.pairMean F B i j hd sub bias
  change |μ.mean (both B F i j)-2*θ*common F i j| ≤ _ at h
  rw [abs_le] at h ⊢
  constructor <;> linarith
end Draw
end Cap07
end
namespace StarMix
open Finset
variable {V : Type} [Fintype V]
theorem twoStep (P : V → V → ℝ) (h : ℝ) (k : ℕ)
    (h0 : 0 ≤ h) (pos : ∀ x y, 0 ≤ P x y)
    (paths : ∀ x y, ∃ S : Finset V, k ≤ S.card ∧ ∀ z ∈ S, h ≤ P x z ∧ h ≤ P z y)
    (x y : V) : k * (h*h) ≤ ∑ z, P x z * P z y:= by
  obtain ⟨S,hS,hp⟩ := paths x y
  calc
    _ ≤ (S.card : ℝ) * (h*h) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (mul_nonneg h0 h0)
    _ = ∑ _z ∈ S, h*h:= by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ S, P x z * P z y:= sum_le_sum fun z hz =>
      mul_le_mul (hp z hz).1 (hp z hz).2 h0 (pos _ _)
    _ ≤ _:= sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (pos _ _) (pos _ _))
end StarMix
namespace SEdg
open Finset
open scoped Classical
variable {Ω V : Type} [Fintype Ω]
noncomputable def mass (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ w, if E w then p w else 0
theorem mono {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) {E F : Ω → Prop}
    (h : ∀ w, E w → F w) : mass p E ≤ mass p F:= by
  unfold mass
  refine sum_le_sum fun w _ => ?_
  by_cases e : E w
  · simp [e,h w e]
  simp [e]
  split <;> simp [hp]
theorem nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (E : Ω → Prop) : 0 ≤ mass p E:= by
  refine sum_nonneg fun w _ => ?_
  split <;> simp [hp]
theorem cover {I : Type} {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (s : Finset I)
    (A : Ω → Prop) (B : I → Ω → Prop) (h : ∀ w, A w → ∃ i ∈ s, B i w) :
    mass p A ≤ ∑ i ∈ s, mass p (B i):= by
  unfold mass
  rw [sum_comm (s:= s)]
  apply sum_le_sum
  intro w _
  have pos (i) (_ : i ∈ s) : 0 ≤ (if B i w then p w else 0):= by
    split <;> simp [hp]
  split
  next hw =>
    obtain ⟨i,hi,he⟩ := h w hw
    simpa only [if_pos he] using single_le_sum pos hi
  exact sum_nonneg pos
def Past {T : Type} (X : ℕ → Ω → V) (i : ℕ) (u : Ω → T) : Prop :=
  ∀ w z, (∀ j < i, X j w = X j z) → u w = u z
def Cap (p : Ω → ℝ) (X : ℕ → Ω → V) (l : ℕ) (r : ℝ) : Prop :=
  ∀ i < l, ∀ (E : Ω → Prop) (u : Ω → V), Past X i E → Past X i u →
    mass p (fun w => E w ∧ X i w = u w) ≤ mass p E * r
def pin (X : ℕ → Ω → V) (s : Finset ℕ) (u : ℕ → Ω → V) (w : Ω) : Prop :=
  ∀ i ∈ s, X i w = u i w
variable {p : Ω → ℝ} {X : ℕ → Ω → V} {l : ℕ} {r : ℝ}
theorem predict (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ)
    (hs : s ⊆ range l) (u : ℕ → Ω → V) (hu : ∀ i ∈ s, Past X i (u i)) :
    mass p (pin X s u) ≤ r^s.card:= by
  induction s using Finset.induction_on_max with
  | empty => simp [mass,pin,total]
  | insert i s h ih =>
    have sub : s ⊆ range l:= (subset_insert _ _).trans hs
    have hl:= mem_range.mp (hs (mem_insert_self _ _))
    have hne : i ∉ s:= fun he => (h _ he).false
    have vis : Past X i (pin X s u):= by
      intro w z agree
      apply propext
      have t (j) (hj : j ∈ s) : X j w = u j w ↔ X j z = u j z:= by
        have hj' := h j hj
        rw [agree j hj',hu j (mem_insert_of_mem hj) w z
          (fun a ha => agree a (ha.trans hj'))]
      exact ⟨fun a j hj => (t j hj).mp (a j hj),fun a j hj => (t j hj).mpr (a j hj)⟩
    rw [card_insert_of_notMem hne,pow_succ]
    refine le_trans (mono hp ?_) ((cap i hl _ _ vis (hu i (mem_insert_self _ _))).trans
      (mul_le_mul_of_nonneg_right (ih sub (fun j hj => hu j (mem_insert_of_mem hj))) hr))
    exact fun _ e => ⟨fun j hj => e j (mem_insert_of_mem hj),e i (mem_insert_self _ _)⟩
def fixed (X : ℕ → Ω → V) (s : Finset ℕ) (a : ℕ → V) : Ω → Prop :=
  pin X s (fun i _ => a i)
theorem fixed_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V) :
    mass p (fixed X s a) ≤ r^s.card :=
  predict hp total hr cap s hs _ (fun _ _ _ _ _ => rfl)
theorem extra (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (i : ℕ) (hi : i < l) (fresh : i ∉ s) (u : Ω → V) (hu : Past X i u) :
    mass p (fun w => fixed X s a w ∧ X i w = u w) ≤ r^s.card * r:= by
  let f:= fun j w => if j = i then u w else a j
  have vis (j) (_ : j ∈ insert i s) : Past X j (f j):= by
    by_cases h : j = i
    · simpa [f,h] using hu
    simp only [f,if_neg h]
    exact fun _ _ _ => rfl
  have b:= predict hp total hr cap _ (insert_subset (mem_range.mpr hi) hs) f vis
  rw [card_insert_of_notMem fresh,pow_succ] at b
  apply le_trans (mono hp ?_) b
  rintro w ⟨h,e⟩ j hj
  rcases mem_insert.mp hj with rfl|hj'
  · simpa [f] using e
  have hji : j ≠ i:= by rintro rfl; contradiction
  simpa [f,hji] using h j hj'
def clash (X : ℕ → Ω → V) (l : ℕ) (w : Ω) : Prop :=
  ∃ i < l, ∃ j < i, X i w = X j w
theorem one_clash (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (inj : Set.InjOn a ↑s) (i j : ℕ) (hi : i < l) (hj : j < i) :
    mass p (fun w => fixed X s a w ∧ X i w = X j w) ≤ r^s.card * r:= by
  by_cases e : i ∈ s
  · by_cases g : j ∈ s
    · have h (w) : ¬ (fixed X s a w ∧ X i w = X j w):= by
        rintro ⟨b,c⟩
        exact hj.ne (inj g e ((b j g).symm.trans (c.symm.trans (b i e))))
      simpa [mass,h] using (show 0 ≤ r^s.card * r by positivity)
    apply le_trans (mono hp ?_) (extra hp total hr cap s hs a j (hj.trans hi) g
      (fun _ => a i) (fun _ _ _ => rfl))
    exact fun w b => ⟨b.1,b.2.symm.trans (b.1 i e)⟩
  exact extra hp total hr cap s hs a i hi e (X j) (fun _ _ he => he j hj)
noncomputable def pairs (l : ℕ) : ℝ:= ∑ i ∈ range l, (i : ℝ)
theorem pairs_eq (l : ℕ) : 2 * pairs l = (l : ℝ) * (l - 1 : ℝ):= by
  induction l with
  | zero => simp [pairs]
  | succ l ih =>
    unfold pairs at *
    rw [sum_range_succ]
    push_cast
    linarith
theorem collide (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (inj : Set.InjOn a ↑s) :
    mass p (fun w => fixed X s a w ∧ clash X l w) ≤ pairs l * (r^s.card * r):= by
  let B:= fun i w => fixed X s a w ∧ ∃ j < i, X i w = X j w
  unfold pairs
  rw [sum_mul]
  refine (cover hp (range l) _ B ?_).trans (sum_le_sum ?_)
  · rintro w ⟨h,i,hi,c⟩
    exact ⟨i,mem_range.mpr hi,h,c⟩
  intro i hi
  have hu : mass p (B i) ≤ ∑ j ∈ range i,
      mass p (fun w => fixed X s a w ∧ X i w = X j w):= by
    apply cover hp
    rintro w ⟨h,j,hj,c⟩
    exact ⟨j,mem_range.mpr hj,h,c⟩
  refine hu.trans ?_
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range i)
    (fun j => mass p (fun w => fixed X s a w ∧ X i w = X j w)) (r^s.card * r)
    (fun j hj => one_clash hp total hr cap s hs a inj i j (mem_range.mp hi) (mem_range.mp hj))
theorem collision_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) :
    mass p (clash X l) ≤ pairs l * r:= by
  by_cases hv : Nonempty V
  · let a : ℕ → V:= fun _ => Classical.choice hv
    simpa [fixed,pin,mass] using collide hp total hr cap ∅ (empty_subset _) a (by simp)
  have : IsEmpty Ω:= ⟨fun w => hv ⟨X 0 w⟩⟩
  simp at total
noncomputable def accepted (p : Ω → ℝ) (F E : Ω → Prop) :=
  (mass p E - mass p (fun w => E w ∧ F w)) / (1 - mass p F)
theorem split_mass (p : Ω → ℝ) (F E : Ω → Prop) :
    mass p (fun w => E w ∧ ¬ F w) + mass p (fun w => E w ∧ F w) = mass p E:= by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by by_cases h : F w <;> simp [h]
theorem conditional (total : ∑ w, p w = 1) (F E : Ω → Prop) :
    accepted p F E = mass p (fun w => E w ∧ ¬ F w) / mass p (fun w => ¬ F w):= by
  have q : mass p (fun w => ¬ F w) + mass p F = 1:= by
    have h1 : mass p (fun _ => True) = 1:= by simp [mass,total]
    simpa only [true_and,h1] using split_mass p F (fun _ => True)
  unfold accepted
  rw [← eq_sub_of_add_eq (split_mass p F E),← eq_sub_of_add_eq q]
theorem reject_cost (b t x y q : ℝ) (hb : 0 ≤ b) (hs : b < 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hxt : x ≤ t) (hy : 0 ≤ y) (hyb : y ≤ t*b)
    (hq : 0 ≤ q) (hqb : q ≤ b) :
    |(x-y)/(1-q) - x| ≤ t*b/(1-b):= by
  have d : 0 < 1-q:= by linarith
  rw [div_sub' d.ne',abs_div,abs_of_pos d]
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg ht hb) (by linarith)
    (show 1-b ≤ 1-q by linarith))
  apply div_le_div_of_nonneg_right _ d.le
  have h:= mul_le_mul hxt hqb hq ht
  have:= mul_nonneg hx hq
  rw [abs_le]
  constructor <;> nlinarith
theorem pins_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V) (inj : Set.InjOn a ↑s) :
    0 < mass p (fun w => ¬ clash X l w) ∧
    |accepted p (clash X l) (fixed X s a) - mass p (fixed X s a)| ≤
      r^s.card * (pairs l * r) / (1 - pairs l * r):= by
  have h:= collision_bound hp total hr cap
  have hsuc : mass p (fun w => ¬ clash X l w) + mass p (clash X l) = 1:= by
    have h1 : mass p (fun _ => True) = 1:= by simp [mass,total]
    simpa only [true_and,h1] using split_mass p (clash X l) (fun _ => True)
  have hq:= nonneg hp (clash X l)
  refine ⟨by linarith,reject_cost _ _ _ _ _ (hq.trans h) small (pow_nonneg hr _)
    (nonneg hp _) (fixed_bound hp total hr cap s hs a) (nonneg hp _) ?_ hq h⟩
  exact (collide hp total hr cap s hs a inj).trans (by apply le_of_eq; ring)
theorem edge_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (i j : ℕ) (hi : i < l) (hj : j < l) (ne : i ≠ j) (x y : V) (xy : x ≠ y) :
    let E:= fun w => X i w = x ∧ X j w = y
    |accepted p (clash X l) E - mass p E| ≤
      r^2 * (pairs l * r) / (1 - pairs l * r):= by
  let a:= fun z => if z = i then x else y
  have sub : ({i,j} : Finset ℕ) ⊆ range l:= by
    simp [insert_subset_iff,hi,hj]
  have inj : Set.InjOn a ↑({i,j} : Finset ℕ):= by
    intro z hz w hw e
    simp only [mem_coe,mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
      simp_all only [a,if_true,if_neg ne.symm,Ne.symm xy]
  have eq : fixed X {i,j} a = fun w => X i w = x ∧ X j w = y:= by
    funext w
    simp [fixed,pin,a,ne.symm]
  have h:= (pins_after_rejection hp total hr cap small _ sub a inj).2
  rw [eq] at h
  simpa [ne] using h
theorem weighted {I : Type} (s : Finset I) (w f : I → ℝ)
    (x e : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, |f i - x| ≤ e) :
    |∑ i ∈ s, w i * f i - (∑ i ∈ s, w i) * x| ≤ (∑ i ∈ s, w i) * e:= by
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
theorem local_survival (u v both a e j : ℝ) (hu : |u-a| ≤ e) (hv : |v-a| ≤ e)
    (h : 0 ≤ both) (hj : both ≤ j) :
    |(1-u-v+both) - (1-a)^2| ≤ 2*e + max j (a^2):= by
  rw [abs_le] at hu hv ⊢
  have h1:= le_max_left j (a^2)
  have h2:= le_max_right j (a^2)
  constructor <;> nlinarith [sq_nonneg a]
theorem track (N : ℕ) (S A q e : ℕ → ℝ) (base : S 0 = A 0)
    (step : ∀ i < N, |S (i+1) - S i * q i| ≤ e i)
    (ideal : ∀ i < N, A (i+1) = A i * q i)
    (unit : ∀ i < N, 0 ≤ q i ∧ q i ≤ 1) :
    |S N - A N| ≤ ∑ i ∈ range N, e i:= by
  induction N with
  | zero => simp [base]
  | succ n ih =>
    have old:= ih (fun i hi => step i (by omega)) (fun i hi => ideal i (by omega))
      (fun i hi => unit i (by omega))
    obtain ⟨hp,hq⟩ := unit n (by omega)
    rw [sum_range_succ,ideal n (by omega),add_comm _ (e n)]
    apply (abs_sub_le _ (S n*q n) _).trans
    apply add_le_add (step n (by omega))
    rw [← sub_mul,abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans old
theorem raw_edge (p₀ π t A b z ε : ℝ) (hA : 0 < A) (hb : 0 < b)
    (flow : π * t * A = 1) (ht : 0 ≤ t)
    (mix : |p₀ - π| ≤ ε * π) (vol : |A - b| ≤ z * b) :
    |p₀ * t - 1/b| ≤ (ε + z)/A:= by
  have h₁ : |p₀ * t * A - 1| ≤ ε:= by
    have u:= mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mix ht) hA.le
    rw [← abs_of_nonneg ht,← abs_mul,← abs_of_nonneg hA.le,← abs_mul] at u
    rw [abs_of_nonneg ht,abs_of_nonneg hA.le] at u
    rw [mul_assoc ε π t,mul_assoc ε,flow,mul_one,sub_mul,sub_mul,flow] at u
    exact u
  have h₂ : |1 - A/b| ≤ z:= by
    rw [← div_self hb.ne',div_sub_div_same,abs_div,abs_of_pos hb,div_le_iff₀ hb,abs_sub_comm]
    exact vol
  rw [le_div_iff₀ hA,← abs_of_nonneg hA.le,← abs_mul,sub_mul,one_div,inv_mul_eq_div]
  exact (abs_sub_le _ 1 _).trans (add_le_add h₁ h₂)
def hit (X : ℕ → Ω → V) (l : ℕ) (x : V) (w : Ω) : Prop :=
  ∃ i < l, X i w = x
theorem hit_sum (total : ∑ w, p w = 1) (X : ℕ → Ω → V) (l : ℕ) (x : V) :
    accepted p (clash X l) (hit X l x) =
      ∑ i ∈ range l, accepted p (clash X l) (fun w => X i w = x):= by
  simp_rw [conditional total,div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  unfold mass
  rw [sum_comm (s:= range l)]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : clash X l w
  · simp [hw]
  by_cases h : hit X l x w
  · obtain ⟨i,hi,e⟩ := h
    have hx : hit X l x w:= ⟨i,hi,e⟩
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [hw,hx,e]
    intro j hj ne
    have hneq : X j w ≠ x:= by
      intro g
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hw ⟨i,hi,j,lt,e.trans g.symm⟩
      exact hw ⟨j,mem_range.mp hj,i,gt,g.trans e.symm⟩
    simp [hneq]
  rw [if_neg (fun t => h t.1),eq_comm]
  exact sum_eq_zero (fun i hi => if_neg (fun a => h ⟨i,mem_range.mp hi,a.1⟩))
theorem one_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (i : ℕ) (hi : i < l) (x : V) :
    |accepted p (clash X l) (fun w => X i w = x) - mass p (fun w => X i w = x)| ≤
      r * (pairs l * r) / (1 - pairs l * r):= by
  have sub : ({i} : Finset ℕ) ⊆ range l:= singleton_subset_iff.mpr (mem_range.mpr hi)
  have eq : fixed X {i} (fun _ => x) = fun w => X i w = x:= by
    funext w
    simp [fixed,pin]
  have h:= (pins_after_rejection hp total hr cap small _ sub (fun _ => x) (by simp)).2
  rw [eq] at h
  simpa using h
theorem hit_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x : V) (a : ℝ) (e : ℕ → ℝ)
    (raw : ∀ i < l, |mass p (fun w => X i w = x) - a| ≤ e i) :
    |accepted p (clash X l) (hit X l x) - l * a| ≤
      l * (r * (pairs l * r) / (1 - pairs l * r)) + ∑ i ∈ range l, e i:= by
  let q:= r * (pairs l * r) / (1 - pairs l * r)
  have aux :
      |∑ i ∈ range l, (accepted p (clash X l) (fun w => X i w = x) - a)| ≤
        ∑ i ∈ range l, (q + e i):= by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    exact fun i hi => (abs_sub_le _ _ _).trans
      (add_le_add (one_after_rejection hp total hr cap small i (mem_range.mp hi) x)
        (raw i (mem_range.mp hi)))
  rw [hit_sum total]
  simpa only [q,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] using aux
theorem double_hit (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x y : V) (xy : x ≠ y) :
    let J:= accepted p (clash X l) (fun w => hit X l x w ∧ hit X l y w)
    0 ≤ J ∧ J ≤ (l : ℝ)^2 * r^2 / (1 - pairs l * r):= by
  let B:= fun (ij : ℕ × ℕ) w => X ij.1 w = x ∧ X ij.2 w = y
  let S:= range l ×ˢ range l
  have bound (z : ℕ × ℕ) (hz : z ∈ S) : mass p (B z) ≤ r^2:= by
    obtain ⟨i,j⟩ := z
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    by_cases ne : i = j
    · subst j
      have no (w : Ω) : ¬ B (i,i) w:= fun h => xy (h.1.symm.trans h.2)
      simpa [mass,no] using sq_nonneg r
    let a:= fun z => if z = i then x else y
    have sub : ({i,j} : Finset ℕ) ⊆ range l :=
      insert_subset hi (singleton_subset_iff.mpr hj)
    have t:= fixed_bound hp total hr cap _ sub a
    have eq : fixed X {i,j} a = B (i,j):= by
      funext w
      simp [fixed,pin,a,B,Ne.symm ne]
    rw [eq] at t
    simpa [ne] using t
  have prob:= collision_bound hp total hr cap
  have pos : 0 < 1 - pairs l * r:= by linarith
  have pos' : 0 < 1 - mass p (clash X l):= by linarith
  let E:= fun w => hit X l x w ∧ hit X l y w
  have h₁ : mass p E ≤ (l : ℝ)^2 * r^2:= by
    refine (cover hp S E B ?_).trans ?_
    · rintro w ⟨⟨i,hi,ex⟩,j,hj,ey⟩
      exact ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,ex,ey⟩
    simpa only [S,card_product,card_range,nsmul_eq_mul,Nat.cast_mul,sq] using
      sum_le_card_nsmul S (fun z => mass p (B z)) (r^2) bound
  have h₂:= mono hp (E:= fun w => E w ∧ clash X l w) (F:= E) (fun w h => h.1)
  have h₃:= nonneg hp (fun w => E w ∧ clash X l w)
  change 0 ≤ accepted p _ E ∧ accepted p _ E ≤ _
  unfold accepted
  refine ⟨div_nonneg (sub_nonneg.mpr h₂) pos'.le,?_⟩
  exact (div_le_div_of_nonneg_right ((sub_le_self _ h₃).trans h₁) pos'.le).trans
    (div_le_div_of_nonneg_left (by positivity) pos (by linarith))
theorem cap_of_atoms [Fintype V]
    (bound : ∀ i < l, ∀ E : Ω → Prop, Past X i E → ∀ x : V,
      mass p (fun w => E w ∧ X i w = x) ≤ mass p E * r) : Cap p X l r:= by
  classical
  intro i hi E u he hu
  have partition (A : Ω → Prop) :
      (∑ v : V, mass p (fun w => A w ∧ u w = v)) = mass p A:= by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_eq_single_of_mem (u w) (mem_univ _)]
    · simp
    exact fun v _ h => if_neg (fun a => h a.2.symm)
  rw [← partition (fun w => E w ∧ X i w = u w),← partition E,sum_mul]
  refine sum_le_sum fun v _ => ?_
  have h : Past X i (fun w => E w ∧ u w = v):= by
    intro w z a
    dsimp only
    rw [he w z a,hu w z a]
  have eq : (fun w => (E w ∧ X i w = u w) ∧ u w = v) =
      (fun w => (E w ∧ u w = v) ∧ X i w = v):= by
    funext w
    by_cases t : u w = v <;> simp [t]
  rw [eq]
  exact bound i hi _ h v
theorem untouched (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x y : V) (xy : x ≠ y) (m : ℝ) (hm : 0 < m) (e : ℕ → ℝ)
    (rawX : ∀ i < l, |mass p (fun w => X i w = x) - 1/m| ≤ e i)
    (rawY : ∀ i < l, |mass p (fun w => X i w = y) - 1/m| ≤ e i) :
    |accepted p (clash X l) (fun w => ¬ hit X l x w ∧ ¬ hit X l y w) -
      ((m-l)/m)^2| ≤
      2 * (l * (r * (pairs l * r) / (1 - pairs l * r)) + ∑ i ∈ range l, e i) +
        max ((l : ℝ)^2 * r^2 / (1 - pairs l * r)) (((l : ℝ) * (1/m))^2):= by
  have k:= double_hit hp total hr cap small x y xy
  have h:= local_survival _ _ _ _ _ _ (hit_bound hp total hr cap small x (1/m) e rawX)
    (hit_bound hp total hr cap small y (1/m) e rawY) k.1 k.2
  have hn : 0 < mass p (fun w => ¬ clash X l w):= by
    have t:= collision_bound hp total hr cap
    have h1 : mass p (fun _ => True) = 1:= by simp [mass,total]
    have q:= split_mass p (clash X l) (fun _ => True)
    simp only [true_and,h1] at q
    linarith
  let A:= hit X l x
  let B:= hit X l y
  let C:= fun w => ¬ clash X l w
  have q : mass p (fun w => (¬ A w ∧ ¬ B w) ∧ C w) =
      mass p C - mass p (fun w => A w ∧ C w) - mass p (fun w => B w ∧ C w) +
        mass p (fun w => (A w ∧ B w) ∧ C w):= by
    unfold mass
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases a : A w <;> by_cases b : B w <;> by_cases c : C w <;> simp [a,b,c]
  have idn : accepted p (clash X l) (fun w => ¬ A w ∧ ¬ B w) =
      1 - accepted p (clash X l) A - accepted p (clash X l) B +
        accepted p (clash X l) (fun w => A w ∧ B w):= by
    simp_rw [conditional total]
    unfold C at q
    rw [q,add_div,sub_div,sub_div,div_self hn.ne']
  rw [idn,show (m-l)/m = 1 - (l : ℝ) * (1/m) by field_simp]
  exact h
end SEdg
namespace SWlk
open Finset
open scoped Classical
noncomputable section
structure Law (S : Type) [Fintype S] where
  p : S → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
variable {S V : Type} [Fintype S] [Fintype V]
def mean (p : Law S) (g : S → ℝ):= ∑ x, p.p x * g x
def pureLaw (x : S) : Law S where
  p y:= if x = y then 1 else 0
  pos y:= by split <;> simp
  total:= by simp
theorem mean_pure (x : S) (g : S → ℝ) : mean (pureLaw x) g = g x:= by
  simp [mean,pureLaw,ite_mul]
def uniform (s : Finset V) (h : s.Nonempty) : Law V where
  p v:= if v ∈ s then 1 / (s.card : ℝ) else 0
  pos v:= by split <;> positivity
  total:= by
    have t : (s.card : ℝ) ≠ 0:= by exact_mod_cast (card_pos.mpr h).ne'
    rw [← sum_filter,show (univ.filter fun v => v ∈ s) = s by ext; simp,
      sum_const,nsmul_eq_mul]
    field_simp
theorem mean_const (q : Law V) (b : ℝ) : mean q (fun _ => b) = b:= by
  unfold mean
  rw [← sum_mul,q.total,one_mul]
def advance (p : Law S) (K : S → Law V) (U : S → V → S) : Law S where
  p y:= ∑ x, p.p x * ∑ v, (K x).p v * (if U x v = y then 1 else 0)
  pos y:= by
    refine sum_nonneg fun x _ => mul_nonneg (p.pos x)
      (sum_nonneg fun v _ => mul_nonneg ((K x).pos v) ?_)
    split <;> simp
  total:= by
    rw [sum_comm]
    conv_rhs => rw [← p.total]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum,sum_comm]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,(K x).total]
theorem transition (p : Law S) (K : S → Law V) (U : S → V → S) (g : S → ℝ) :
    mean (advance p K U) g = mean p (fun x => mean (K x) (fun v => g (U x v))):= by
  unfold mean
  simp only [advance,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
def run (p : Law S) (K : ℕ → S → Law V) (U : ℕ → S → V → S) : ℕ → Law S
  | 0 => p
  | n+1 => advance (run p K U n) (K n) (U n)
theorem evolve (p : Law S) (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (n : ℕ) (g : S → ℝ) :
    mean (run p K U (n+1)) g =
    mean (run p K U n) (fun x => mean (K n x) (fun v => g (U n x v))) :=
  transition _ _ _ _
theorem mass_mean (p : Law S) (E : S → Prop) :
    SEdg.mass p.p E = mean p (fun x => if E x then 1 else 0):= by
  simp [SEdg.mass,mean,mul_ite]
variable {L : ℕ}
abbrev Tape (L : ℕ) (V : Type):= Fin L → V
def read (v₀ : V) (i : ℕ) (x : Tape L V) : V :=
  if h : i < L then x ⟨i,h⟩ else v₀
def write (i : ℕ) (x : Tape L V) (v : V) : Tape L V :=
  fun j => if j.val = i then v else x j
omit [Fintype V] in
theorem same (v₀ : V) (i : ℕ) (hi : i < L) (x : Tape L V) (v : V) :
    read v₀ i (write i x v) = v:= by simp [read,write,hi]
omit [Fintype V] in
theorem before (v₀ : V) (i j : ℕ) (hj : j < i) (x : Tape L V) (v : V) :
    read v₀ j (write i x v) = read v₀ j x:= by
  simp [read,write,hj.ne]
def paths (v₀ : V) (K : ℕ → Tape L V → Law V) :=
  run (pureLaw (fun _ => v₀)) K write
theorem stable (v₀ : V) (K : ℕ → Tape L V → Law V) (i n : ℕ)
    (g : Tape L V → ℝ) (hg : SEdg.Past (read v₀) i g) (hn : i ≤ n) :
    mean (paths v₀ K n) g = mean (paths v₀ K i) g:= by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    unfold paths
    rw [evolve]
    refine sum_congr rfl fun x _ => ?_
    have e : (fun v => g (write n x v)) = fun _ : V => g x:= by
      funext v
      exact hg _ _ (fun j hj => before v₀ n j (hj.trans_le hn) x v)
    dsimp only
    rw [e,mean_const]
theorem event_stable (v₀ : V) (K : ℕ → Tape L V → Law V) (i n : ℕ)
    (E : Tape L V → Prop) (he : SEdg.Past (read v₀) i E) (hn : i ≤ n) :
    SEdg.mass (paths v₀ K n).p E = SEdg.mass (paths v₀ K i).p E:= by
  rw [mass_mean,mass_mean]
  apply stable _ _ _ _ _ _ hn
  intro x y h
  dsimp only
  rw [he _ _ h]
theorem reveal (v₀ : V) (K : ℕ → Tape L V → Law V) (i : ℕ) (hi : i < L)
    (E : Tape L V → Prop) (he : SEdg.Past (read v₀) i E) (a : V) :
    SEdg.mass (paths v₀ K L).p (fun x => E x ∧ read v₀ i x = a) =
      ∑ x, if E x then (paths v₀ K i).p x * (K i x).p a else 0:= by
  have vis : SEdg.Past (read v₀) (i+1)
      (fun x : Tape L V => E x ∧ read v₀ i x = a):= by
    intro x y h
    dsimp only
    rw [he x y (fun j hj => h j (by omega)),h i (by omega)]
  rw [event_stable _ _ _ _ _ vis hi,mass_mean]
  unfold paths
  rw [evolve]
  refine sum_congr rfl fun x _ => ?_
  have pre (v : V) : E (write i x v) = E x :=
    he _ _ (fun j hj => before v₀ i j hj x v)
  by_cases b : E x <;> simp [mean,pre,same v₀ i hi,b,mul_ite]
theorem cap (v₀ : V) (K : ℕ → Tape L V → Law V) (r : ℝ)
    (bound : ∀ i < L, ∀ x v, (K i x).p v ≤ r) :
    SEdg.Cap (paths v₀ K L).p (read v₀) L r:= by
  apply SEdg.cap_of_atoms
  intro i hi E he a
  rw [reveal _ _ i hi E he,event_stable _ _ _ _ _ he hi.le]
  unfold SEdg.mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases b : E x
  · simp only [if_pos b]
    exact mul_le_mul_of_nonneg_left (bound i hi x a) ((paths v₀ K i).pos x)
  simp [b]
def kernel (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (x : Tape L V) : Law V :=
  if i = 0 then ρ else P (read v₀ (parent i) x)
theorem joint (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (a b : V) :
    let p:= paths v₀ (kernel (L:= L) v₀ parent ρ P) L
    SEdg.mass p.p (fun x => read v₀ (parent i) x = a ∧ read v₀ i x = b) =
      SEdg.mass p.p (fun x => read v₀ (parent i) x = a) * (P a).p b:= by
  have he : SEdg.Past (read v₀) i (fun x : Tape L V => read v₀ (parent i) x = a) :=
    fun x y e => by dsimp; rw [e _ h]
  dsimp only
  rw [reveal _ _ _ hi _ he,event_stable _ _ _ _ _ he hi.le]
  unfold SEdg.mass
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : read v₀ (parent i) x = a <;> simp [kernel,show i ≠ 0 by omega,e]
def walk (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (x : V):= uniform (N x) (hn x)
theorem tree_cap (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V)
    (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (r : ℝ)
    (root : ∀ v, ρ.p v ≤ r) (deg : ∀ x, 1 / ((N x).card : ℝ) ≤ r) :
    SEdg.Cap (paths v₀ (kernel (L:= L) v₀ parent ρ (walk N hn)) L).p (read v₀) L r:= by
  apply cap
  intro i _ x v
  by_cases e : i = 0
  · simpa [kernel,e] using root v
  simp only [kernel,if_neg e,walk,uniform]
  split
  · exact deg _
  exact (ρ.pos v).trans (root v)
def vol (N : V → Finset V) : ℝ:= ∑ x, ((N x).card : ℝ)
def degreeLaw (N : V → Finset V) (ha : 0 < vol N) : Law V where
  p x:= (N x).card / vol N
  pos x:= by positivity
  total:= by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ ha.ne'
theorem flow (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (ha : 0 < vol N)
    (x y : V) (h : y ∈ N x) :
    (degreeLaw N ha).p x * (walk N hn x).p y * vol N = 1:= by
  have hd : 0 < ((N x).card : ℝ):= by exact_mod_cast card_pos.mpr (hn x)
  simp only [degreeLaw,walk,uniform,if_pos h]
  field_simp
theorem stationary (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (ha : 0 < vol N)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) (y : V) :
    mean (degreeLaw N ha) (fun x => (walk N hn x).p y) = (degreeLaw N ha).p y:= by
  have eq (x : V) : (degreeLaw N ha).p x * (walk N hn x).p y =
      (degreeLaw N ha).p y * (walk N hn y).p x:= by
    by_cases e : y ∈ N x
    · apply mul_right_cancel₀ ha.ne'
      rw [flow N hn ha _ _ e,flow N hn ha _ _ ((sym x y).mp e)]
    simp [walk,uniform,e,mt (sym x y).mpr e]
  simp only [mean,eq,← mul_sum,(walk N hn y).total,mul_one]
def reject (p : Law S) (F : S → Prop) (h : 0 < SEdg.mass p.p (fun s => ¬F s)) :
    Law S where
  p s:= (if ¬F s then p.p s else 0) / SEdg.mass p.p (fun x => ¬F x)
  pos s:= div_nonneg (by split <;> simp [p.pos]) h.le
  total:= by
    simp only [div_eq_mul_inv,← sum_mul]
    refine Eq.trans ?_ (mul_inv_cancel₀ h.ne')
    congr 1
    refine sum_congr rfl fun s _ => ?_
    by_cases e : F s <;> simp [e]
theorem accepted_law (p : Law S) (F : S → Prop) (h : 0 < SEdg.mass p.p (fun s => ¬F s))
    (E : S → Prop) :
    SEdg.mass (reject p F h).p E = SEdg.accepted p.p F E:= by
  rw [SEdg.conditional p.total]
  unfold SEdg.mass
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : E s <;> simp [e,reject,SEdg.mass,div_eq_mul_inv]
theorem feasible (p : Law (Tape L V)) (v₀ : V) (r : ℝ) (hr : 0 ≤ r)
    (hc : SEdg.Cap p.p (read v₀) L r) (hs : SEdg.pairs L * r < 1) :
    0 < SEdg.mass p.p (fun x => ¬SEdg.clash (read v₀) L x):= by
  have h:= (SEdg.collision_bound p.pos p.total hr hc).trans_lt hs
  have s:= SEdg.split_mass p.p (SEdg.clash (read v₀) L) (fun _ => True)
  simp only [true_and,show SEdg.mass p.p (fun _ => True) = 1 by
    simp [SEdg.mass,p.total]] at s
  linarith
def marginal (v₀ : V) (p : Law (Tape L V)) (i : ℕ) : Law V where
  p a:= SEdg.mass p.p (fun x => read v₀ i x = a)
  pos a:= SEdg.nonneg p.pos _
  total:= by
    unfold SEdg.mass
    rw [sum_comm]
    simp [p.total]
theorem propagation (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (y : V) :
    let p:= paths v₀ (kernel (L:= L) v₀ parent ρ P) L
    (marginal v₀ p i).p y = mean (marginal v₀ p (parent i)) (fun x => (P x).p y):= by
  simp only [mean,marginal,← joint v₀ parent ρ P i hi h]
  unfold SEdg.mass
  rw [sum_comm (s:= univ (α:= V))]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : read v₀ i x = y <;> simp [e]
theorem root (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (hl : 0 < L) (y : V) :
    let p:= paths v₀ (kernel (L:= L) v₀ parent ρ P) L
    (marginal v₀ p 0).p y = ρ.p y:= by
  have he : SEdg.Past (read v₀) 0 (fun _ : Tape L V => True):= fun _ _ _ => rfl
  have h:= reveal v₀ (kernel v₀ parent ρ P) 0 hl _ he y
  simpa only [true_and,if_true,kernel,← sum_mul,Law.total,one_mul,marginal] using h
theorem column (p π : Law V) (q : V → ℝ) (b δ R : ℝ)
    (stat : mean π q = b) (minor : ∀ x, δ*b ≤ q x)
    (near : ∀ x, |p.p x - π.p x| ≤ R * π.p x) :
    |mean p q - b| ≤ ((1-δ)*R)*b:= by
  have s : ∑ x, π.p x * (q x-δ*b) = b-δ*b:= by
    unfold mean at stat
    simp only [mul_sub,sum_sub_distrib,← sum_mul,stat,π.total,one_mul]
  have e : ∑ x, (p.p x - π.p x)*(q x-δ*b) = mean p q-b:= by
    simp only [sub_mul,sum_sub_distrib,s]
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul]
    ring
  rw [← e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, R*(π.p x*(q x-δ*b)):= by
      refine sum_le_sum fun x _ => ?_
      have h:= sub_nonneg.mpr (minor x)
      rw [abs_mul,abs_of_nonneg h,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (near x) h
    _ = _:= by rw [← mul_sum,s]; ring
def two (P : V → Law V) (x y : V):= mean (P x) (fun z => (P z).p y)
theorem twice (p : Law V) (P : V → Law V) (y : V) :
    mean p (fun x => two P x y) =
      ∑ z, mean p (fun x => (P x).p z) * (P z).p y:= by
  simp only [mean,two,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
theorem grandchild (v₀ : V) (parent : ℕ → ℕ) (ρ π : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (g : parent (parent i) < parent i)
    (k : ℕ) (a δ R : ℝ) (ha : 0 ≤ a)
    (common : ∀ x y, ∃ B : Finset V, k ≤ B.card ∧ ∀ z ∈ B, a ≤ (P x).p z ∧ a ≤ (P z).p y)
    (stat : ∀ y, mean π (fun x => (P x).p y) = π.p y)
    (minor : ∀ y, δ * π.p y ≤ k*(a*a)) :
    let p:= paths v₀ (kernel (L:= L) v₀ parent ρ P) L
    (∀ x, |(marginal v₀ p (parent (parent i))).p x - π.p x| ≤ R * π.p x) →
    ∀ y, |(marginal v₀ p i).p y - π.p y| ≤ ((1-δ)*R)*π.p y:= by
  intro p near y
  have s : mean π (fun x => two P x y) = π.p y:= by
    rw [twice]
    simp only [stat]
    exact stat y
  have u (x : V) : δ * π.p y ≤ two P x y :=
    (minor y).trans (StarMix.twoStep (fun x z => (P x).p z) a k ha
      (fun x => (P x).pos) common x y)
  have c:= column _ _ _ _ _ _ s u near
  rw [twice] at c
  have d (z : V) : (marginal v₀ p (parent i)).p z = mean (marginal v₀ p (parent (parent i))) (fun x => (P x).p z) :=
    propagation v₀ parent ρ P (parent i) (h.trans hi) g z
  simp_rw [← d] at c
  have dy : (marginal v₀ p i).p y = mean (marginal v₀ p (parent i)) (fun x => (P x).p y) :=
    propagation v₀ parent ρ P i hi h y
  rw [dy]
  exact c
end
end SWlk
namespace SStop
open SWlk Finset Real
open scoped Classical
noncomputable section
variable {S V I : Type} [Fintype S] [Fintype V]
def bad (Y : I → S → ℝ) (R : S → ℝ) (s : S) : Prop :=
  ∃ i, R s ≤ |Y i s|
def stop (Y : I → S → ℝ) (R : S → ℝ) (U : ℕ → S → V → S)
    (j : ℕ) (s : S) (v : V):= if bad Y R s then s else U j s v
def change (U : ℕ → S → V → S) (g : S → ℝ) (j : ℕ) (s : S) (v : V) :=
  g (U j s v) - g s
structure Control (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c : ℝ) (n : ℕ) : Prop where
  drift : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i v, 0 < (K j s).p v →
    |mean (K j s) (change U (Y i) j s)| ≤ R (U j s v) - R s
  noise : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i v, 0 < (K j s).p v →
    |change U (Y i) j s v - mean (K j s) (change U (Y i) j s)| ≤ c
variable [Fintype I] (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)
def stopped (j : ℕ):= run (pureLaw s₀) K (stop Y R U) j
def incoming (j : ℕ) :=
  mean (stopped K U Y R s₀ j) fun s =>
    if bad Y R s then 0 else mean (K j s) (fun v => if bad Y R (U j s v) then 1 else 0)
omit [Fintype I] in
theorem first_exit (n : ℕ) :
    SEdg.mass (stopped K U Y R s₀ n).p (bad Y R) =
    (if bad Y R s₀ then 1 else 0) + ∑ j ∈ range n, incoming K U Y R s₀ j:= by
  induction n with
  | zero => simp [mass_mean,stopped,run,mean_pure]
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,← ih,mass_mean,mass_mean]
    unfold incoming stopped
    rw [evolve]
    unfold mean
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases b : bad Y R s <;> simp [stop,b,(K n s).total]
omit [Fintype I] [Fintype S] in
theorem normalized (q : Law V) (X D : V → ℝ) (m l f e : ℝ)
    (hm : l < m) (_hl : 0 ≤ l)
    (eq : ∀ v, 0 < q.p v → X v = (m*f-D v)/(m-l)-f)
    (bounds : ∀ v, 0 < q.p v → 0 ≤ D v ∧ D v ≤ l)
    (dr : |mean q D - l*f| ≤ e) :
    |mean q X| ≤ e/(m-l) ∧ ∀ v, 0 < q.p v → |X v - mean q X| ≤ l/(m-l):= by
  have hd:= sub_pos.mpr hm
  have eX (v : V) (h : 0 < q.p v) : X v = (l*f-D v)/(m-l):= by
    rw [eq v h]; field_simp; ring
  have avg : mean q X = (l*f-mean q D)/(m-l):= by
    have a : mean q X = mean q (fun v => (l*f-D v)/(m-l)):= by
      refine sum_congr rfl fun v _ => ?_
      rcases (q.pos v).eq_or_lt with h|h
      · simp [← h]
      rw [eX v h]
    rw [a]
    simp only [mean,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,q.total,one_mul]
  rw [avg]
  constructor
  · rw [abs_div,abs_of_pos hd,abs_sub_comm]
    exact div_le_div_of_nonneg_right dr hd.le
  intro v hv
  have low : 0 ≤ mean q D:= by
    refine sum_nonneg fun w _ => ?_
    rcases (q.pos w).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (bounds w h).1
  have high : mean q D ≤ l:= by
    conv_rhs => rw [← mean_const q l]
    refine sum_le_sum fun w _ => ?_
    rcases (q.pos w).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (bounds w h).2 h.le
  rw [eX v hv,← sub_div,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  obtain ⟨a,b⟩ := bounds v hv
  rw [abs_le]
  constructor <;> linarith
def removed (X : ℕ → S → V) (l : ℕ) (A : Finset V) (s : S) : ℝ :=
  ∑ x ∈ A, if SEdg.hit X l x s then (1 : ℝ) else 0
omit [Fintype V] [Fintype I] in
theorem test_drift (p : Law S) (X : ℕ → S → V) (l : ℕ) (A : Finset V)
    (r a : ℝ) (e : ℕ → ℝ) (hr : 0 ≤ r)
    (cap : SEdg.Cap p.p X l r) (small : SEdg.pairs l * r < 1)
    (ok : 0 < SEdg.mass p.p (fun s => ¬SEdg.clash X l s))
    (raw : ∀ x ∈ A, ∀ i < l, |SEdg.mass p.p (fun w => X i w = x) - a| ≤ e i) :
    |mean (reject p (SEdg.clash X l) ok) (removed X l A) - l*(A.card*a)| ≤
    A.card * (l * (r * (SEdg.pairs l * r) / (1 - SEdg.pairs l * r)) +
      ∑ i ∈ range l, e i):= by
  let q:= reject p (SEdg.clash X l) ok
  have eq : mean q (removed X l A) =
      ∑ x ∈ A, SEdg.accepted p.p (SEdg.clash X l) (SEdg.hit X l x):= by
    simp only [mean,removed,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← accepted_law p _ ok,mass_mean]
    rfl
  rw [eq,mul_left_comm (l : ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib,
    ← nsmul_eq_mul A.card,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
    SEdg.hit_bound p.pos p.total hr cap small x a e (raw x hx))
omit [Fintype V] [Fintype I] [Fintype S] in
theorem removed_range (X : ℕ → S → V) (l : ℕ) (A : Finset V) (s : S) :
    0 ≤ removed X l A s ∧ removed X l A s ≤ l:= by
  have sub : A.filter (fun x => SEdg.hit X l x s) ⊆ (range l).image (fun j => X j s):= by
    intro x hx
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨i,mem_range.mpr hi,e⟩
  have h:= (card_le_card sub).trans card_image_le
  rw [card_range] at h
  unfold removed
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ⟨by positivity,by exact_mod_cast h⟩
omit [Fintype I] [Fintype S] [Fintype V] in
theorem positive_term {T : Type} [Fintype T] (f : T → ℝ) (h : 0 < ∑ x, f x) :
    ∃ x, 0 < f x:= by
  by_contra! e
  exact (not_lt.mpr (sum_nonpos fun x _ => e x)) h
theorem barrier (r a b : ℕ → ℝ) (hr : 0 ≤ r 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (step : ∀ j, r (j+1) ≤ (1+b j)*r j + a j) (n : ℕ) :
    r n ≤ exp (∑ j ∈ range n, b j) * (r 0 + ∑ j ∈ range n, a j):= by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ,exp_add,← add_assoc (r 0),mul_add]
    have h:= sum_nonneg (s:= range j) fun i _ => hb i
    have k:= sum_nonneg (s:= range j) fun i _ => ha i
    apply (step j).trans
    apply add_le_add
    · calc
        _ ≤ (1+b j)*(exp (∑ i ∈ range j, b i)*(r 0+∑ i ∈ range j, a i)) :=
          mul_le_mul_of_nonneg_left ih (by linarith [hb j])
        _ ≤ exp (b j)*(exp (∑ i ∈ range j, b i)*(r 0+∑ i ∈ range j, a i)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (b j)]) (by positivity)
        _ = _:= by ring
    exact le_mul_of_one_le_left (ha j) (by rw [← exp_add,Real.one_le_exp_iff]; exact add_nonneg h (hb j))
end
end SStop
namespace SCut
open Finset
open scoped Classical
variable (p : ℕ → ℕ)
inductive Below : ℕ → ℕ → Prop
| self (i : ℕ) : Below i i
| down {i j : ℕ} (lt : p j < j) (h : Below i (p j)) : Below i j
variable {p}
theorem prior {x y : ℕ} (h : Below p x y) : x ≤ y:= by
  induction h with
  | self => exact le_rfl
  | down lt _ ih => exact ih.trans lt.le
def Closed (p : ℕ → ℕ) (S : Finset ℕ) :=
  0 ∈ S ∧ ∀ x ∈ S, x ≠ 0 → p x ∈ S ∧ p x < x
noncomputable def cone (p : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  S.filter (Below p x)
noncomputable def children (p : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  S.filter (fun y => p y = x ∧ x < y)
theorem first {S : Finset ℕ} (cl : Closed p S) {x y : ℕ}
    (h : Below p x y) (hy : y ∈ S) :
    y = x ∨ ∃ z ∈ children p S x, Below p z y:= by
  induction h with
  | self => exact Or.inl rfl
  | @down j lt _ ih =>
    right
    rcases ih (cl.2 j hy (by omega)).1 with e|⟨z,hz,b⟩
    · exact ⟨j,mem_filter.mpr ⟨hy,e,by omega⟩,.self _⟩
    exact ⟨z,hz,.down lt b⟩
theorem allRoot {S : Finset ℕ} (cl : Closed p S) (y : ℕ) (hy : y ∈ S) :
    Below p 0 y:= by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases b : y = 0
    · subst y; exact .self _
    obtain ⟨u,t⟩ := cl.2 y hy b
    exact .down t (ih _ t u)
theorem bound {S : Finset ℕ} (cl : Closed p S) {x d K : ℕ}
    (deg : (children p S x).card ≤ d)
    (light : ∀ z ∈ children p S x, (cone p S z).card < K) :
    (cone p S x).card ≤ 1+d*K:= by
  have sub : cone p S x ⊆ insert x ((children p S x).biUnion (cone p S)):= by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    rcases first cl b a with e|⟨z,hz,h⟩
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨a,h⟩⟩))
  have s:= sum_le_sum (s:= children p S x) fun z hz => (light z hz).le
  rw [sum_const,smul_eq_mul] at s
  have b:= (card_biUnion_le.trans s).trans (Nat.mul_le_mul_right K deg)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
inductive Schedule (p : ℕ → ℕ) (d K : ℕ) : Finset ℕ → ℕ → Prop
| start {S} (cl : Closed p S) (small : S.card ≤ 1+d*K) : Schedule p d K S 0
| push {S B q x} (prev : Schedule p d K S q)
    (dis : Disjoint S B) (lo : K ≤ B.card) (hi : B.card ≤ 1+d*K)
    (r : x ∈ B) (out : p x ∈ S) (lt : p x < x)
    (inside : ∀ y ∈ B, y ≠ x → p y ∈ B ∧ p y < y) :
    Schedule p d K (S ∪ B) (q+1)
theorem splitTree (S : Finset ℕ) (cl : Closed p S) (d K : ℕ)
    (deg : ∀ i, (children p S i).card ≤ d) :
    ∃ q, Schedule p d K S q ∧ q*K < S.card:= by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let H:= S.filter fun i => 0 < i ∧ K ≤ (cone p S i).card
    by_cases ex : H.Nonempty
    · let x:= H.max' ex
      obtain ⟨hx,nz,big⟩ := mem_filter.mp (show x ∈ H from max'_mem _ _)
      let B:= cone p S x
      have root : x ∈ B:= mem_filter.mpr ⟨hx,.self _⟩
      have sub : B ⊆ S:= filter_subset _ _
      have light : ∀ z ∈ children p S x, (cone p S z).card < K:= by
        intro z hz
        obtain ⟨u,_,l⟩ := mem_filter.mp hz
        by_contra! h
        exact (not_le.mpr l) (le_max' H z (mem_filter.mpr ⟨u,by omega,h⟩))
      have small:= bound cl (deg x) light
      have rest : Closed p (S \ B):= by
        constructor
        · exact mem_sdiff.mpr ⟨cl.1,fun h => (not_le.mpr nz) (prior (mem_filter.mp h).2)⟩
        intro y hy y0
        obtain ⟨s,n⟩ := mem_sdiff.mp hy
        obtain ⟨a,b⟩ := cl.2 y s y0
        exact ⟨mem_sdiff.mpr ⟨a,fun h => n (mem_filter.mpr
          ⟨s,.down b (mem_filter.mp h).2⟩)⟩,b⟩
      obtain ⟨q,sched,nb⟩ := ih (S \ B)
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 root⟩ rest (fun i =>
          (card_le_card (show children p (S \ B) i ⊆ children p S i from
            fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,
              (mem_filter.mp h).2⟩)).trans (deg i))
      obtain ⟨hp,l⟩ := cl.2 x hx nz.ne'
      have out : p x ∈ S \ B :=
        mem_sdiff.mpr ⟨hp,fun h => (not_le.mpr l) (prior (mem_filter.mp h).2)⟩
      have inside : ∀ y ∈ B, y ≠ x → p y ∈ B ∧ p y < y:= by
        intro y hy ne
        obtain ⟨a,b⟩ := mem_filter.mp hy
        cases b with
        | self => exact (ne rfl).elim
        | down lt h => exact ⟨mem_filter.mpr ⟨(cl.2 _ a (by omega)).1,h⟩,lt⟩
      have t:= Schedule.push sched sdiff_disjoint (B:= B) big small root out l inside
      rw [sdiff_union_of_subset sub] at t
      rw [card_sdiff_of_subset sub] at nb
      refine ⟨q+1,t,?_⟩
      change K ≤ B.card at big
      rw [Nat.add_mul,one_mul]; omega
    have light : ∀ z ∈ children p S 0, (cone p S z).card < K:= by
      intro z hz
      obtain ⟨u,_,l⟩ := mem_filter.mp hz
      exact lt_of_not_ge fun h => ex ⟨z,mem_filter.mpr ⟨u,l,h⟩⟩
    have eq : cone p S 0 = S:= filter_true_of_mem (allRoot cl)
    have b:= bound cl (deg 0) light
    rw [eq] at b
    exact ⟨0,.start cl b,by simpa using card_pos.mpr (show S.Nonempty from ⟨0,cl.1⟩)⟩
theorem shallow {S : Finset ℕ} {r d : ℕ} (f : ℕ → ℕ)
    (step : ∀ i ∈ S, i ≠ r → p i ∈ S ∧ p i < i ∧ f i = f (p i)+1)
    (deg : ∀ i, (children p S i).card ≤ d) (R : ℕ) :
    (S.filter fun i => f i < R).card ≤ (d+1)^R:= by
  induction R with
  | zero => simp
  | succ R ih =>
    let A:= S.filter fun i => f i < R
    have sub : (S.filter fun i => f i < R+1) ⊆ insert r (A.biUnion (children p S)):= by
      intro i h
      obtain ⟨a,b⟩ := mem_filter.mp h
      by_cases e : i = r
      · exact mem_insert.mpr (.inl e)
      obtain ⟨s,t,u⟩ := step i a e
      exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨p i,mem_filter.mpr ⟨s,by omega⟩,
        mem_filter.mpr ⟨a,rfl,t⟩⟩))
    have b:= card_biUnion_le.trans (sum_le_sum (s:= A) fun i _ => deg i)
    rw [sum_const,smul_eq_mul] at b
    have v:= b.trans (Nat.mul_le_mul_right d ih)
    have u : 0 < (d+1)^R:= by positivity
    rw [pow_succ,Nat.mul_add,Nat.mul_one]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
end SCut
namespace StarLocal
open Finset SWlk SStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
abbrev size (V : Type) [Fintype V] : ℝ:= Fintype.card V
structure Window (V : Type) [Fintype V] where
  N : V → Finset V
  sym : ∀ x y, y ∈ N x ↔ x ∈ N y
  β : ℝ
  D : ℝ
  θ : ℝ
  k : ℕ
  pos : 0 < size V
  db : 0 < β
  low : β ≤ D - θ
  spread : ∀ x, |((N x).card : ℝ) - D * size V| ≤ θ * size V
  co : ∀ x y, k ≤ (N x ∩ N y).card
namespace Window
variable (w : Window V)
def r:= 1 / (w.β * size V)
def δ:= (w.k : ℝ) * w.β / size V
theorem deg (x : V) : w.β * size V ≤ ((w.N x).card : ℝ):= by
  have h:= (abs_le.mp (w.spread x)).1
  linarith [mul_le_mul_of_nonneg_right w.low w.pos.le]
theorem live (x : V) : (w.N x).Nonempty:= by
  apply card_pos.mp
  exact_mod_cast (mul_pos w.db w.pos).trans_le (w.deg x)
theorem volume :
    w.β * size V ^ 2 ≤ vol w.N ∧ vol w.N ≤ size V ^ 2 ∧
    |vol w.N - w.D * size V ^ 2| ≤ w.θ * size V ^ 2:= by
  have a:= sum_le_sum (s:= univ) fun x _ => w.deg x
  have b:= sum_le_sum (s:= univ) fun x _ =>
    (show ((w.N x).card : ℝ) ≤ size V by exact_mod_cast card_le_univ _)
  have c:= (abs_sum_le_sum_abs (fun x => ((w.N x).card : ℝ) - w.D * size V) univ).trans
    (sum_le_sum fun x _ => w.spread x)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at a b c
  change |vol w.N - size V * (w.D * size V)| ≤ size V * (w.θ * size V) at c
  rw [show size V * (w.D * size V) = w.D * size V ^ 2 by ring,
      show size V * (w.θ * size V) = w.θ * size V ^ 2 by ring] at c
  exact ⟨by unfold vol size; linarith, by unfold vol size; linarith,c⟩
theorem vpos : 0 < vol w.N :=
  (mul_pos w.db (pow_pos w.pos 2)).trans_le w.volume.1
def π:= degreeLaw w.N w.vpos
def P:= walk w.N w.live
theorem capπ (x : V) : w.π.p x ≤ w.r:= by
  have hm:= w.pos
  have hb:= w.db
  change ((w.N x).card : ℝ) / vol w.N ≤ 1 / (w.β * size V)
  rw [div_le_div_iff₀ w.vpos (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right
    (show ((w.N x).card : ℝ) ≤ size V by exact_mod_cast card_le_univ _)
    (by positivity)).trans (by linarith [w.volume.1])
theorem flat (x : V) : |w.π.p x - 1 / size V| ≤ 2 * w.θ * w.r:= by
  have hm:= w.pos
  have hb:= w.db
  have hθ : 0 ≤ w.θ:= nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (w.spread x)) hm
  have d:= abs_le.mp (w.spread x)
  have e:= abs_le.mp w.volume.2.2
  change |((w.N x).card : ℝ) / vol w.N - 1 / size V| ≤ 2*w.θ*(1/(w.β*size V))
  have hv:= w.vpos
  rw [show ((w.N x).card : ℝ)/vol w.N - 1/size V = (((w.N x).card : ℝ)*size V - vol w.N)/(vol w.N*size V) by field_simp,abs_div,abs_of_pos (mul_pos hv hm),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*w.θ*size V^2:= by
      rw [abs_le]; constructor <;>
        linarith [mul_le_mul_of_nonneg_right d.1 hm.le,mul_le_mul_of_nonneg_right d.2 hm.le]
    _ ≤ _:= by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left w.volume.1 hθ]
theorem minor (x : V) : w.δ * w.π.p x ≤ w.k * ((1/size V)*(1/size V)):= by
  have hm:= w.pos
  have hb:= w.db
  unfold δ
  refine (mul_le_mul_of_nonneg_left (w.capπ x) (by positivity)).trans_eq ?_
  unfold r
  field_simp
theorem common (x y : V) :
    ∃ B : Finset V, w.k ≤ B.card ∧ ∀ z ∈ B, 1/size V ≤ (w.P x).p z ∧
      1/size V ≤ (w.P z).p y:= by
  have lb (u v : V) (h : v ∈ w.N u) : 1/size V ≤ (w.P u).p v:= by
    simp only [P,walk,uniform,if_pos h]
    exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr (w.live u))
      (by exact_mod_cast card_le_univ _)
  refine ⟨_,w.co x y,fun z hz => ?_⟩
  exact ⟨lb x z (mem_inter.mp hz).1,lb z y ((w.sym y z).mp (mem_inter.mp hz).2)⟩
theorem seed (ρ : Law V) (h : ∀ x, ρ.p x ≤ w.r) (x : V) :
    |ρ.p x - w.π.p x| ≤ (1/w.β^2)*w.π.p x:= by
  have hm:= w.pos
  have hb:= w.db
  have hv:= w.vpos
  calc
    _ ≤ w.r:= by rw [abs_le]; constructor <;> linarith [h x,w.capπ x,ρ.pos x,w.π.pos x]
    _ ≤ _:= by
      change 1/(w.β*size V) ≤ 1/w.β^2 * (((w.N x).card : ℝ)/vol w.N)
      field_simp
      nlinarith [w.volume.2.1,mul_le_mul_of_nonneg_right (w.deg x) hm.le]
theorem external (A : Finset V) (ha : w.β * size V ≤ (A.card : ℝ)) :
    ∃ h : A.Nonempty, ∀ x, (uniform A h).p x ≤ w.r:= by
  have h:= mul_pos w.db w.pos
  refine ⟨card_pos.mp (by exact_mod_cast h.trans_le ha),fun x => ?_⟩
  simp only [uniform,r]
  split
  · exact one_div_le_one_div_of_le h ha
  · exact (one_div_pos.mpr h).le
structure Order (L : ℕ) where
  par : ℕ → ℕ
  depth : ℕ → ℕ
  zero : depth 0 = 0
  prior : ∀ i, 0 < i → i < L → par i < i
  inc : ∀ i, 0 < i → i < L → depth i = depth (par i) + 1
variable (o : Order L) (v : V) (ρ : Law V)
def raw:= paths v (kernel (L:= L) v o.par ρ w.P) L
def rel (B : ℝ) (i : ℕ):= (1-w.δ)^(o.depth i / 2) * B
theorem decay (B : ℝ) (rootNear : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x)
    (i : ℕ) (hi : i < L) (y : V) :
    |(marginal v (w.raw o v ρ) i).p y - w.π.p y| ≤ w.rel o B i * w.π.p y:= by
  have st:= stationary w.N w.live w.vpos w.sym
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    by_cases h0 : i = 0
    · subst i
      unfold raw
      rw [root v o.par ρ w.P hi,rel,o.zero]
      simpa using rootNear y
    have h:= o.prior i (by omega) hi
    have d:= o.inc i (by omega) hi
    by_cases hp : o.par i = 0
    · have z : w.rel o B i = B:= by simp [rel,d,hp,o.zero]
      rw [z]
      unfold raw
      rw [propagation v o.par ρ w.P i hi h y]
      have c:= column (marginal v (w.raw o v ρ) (o.par i)) w.π
        (fun x => (w.P x).p y) (w.π.p y) 0 B (st y)
        (fun x => by simpa using (w.P x).pos y) (by
          intro x
          simpa only [hp,rel,o.zero,Nat.zero_div,pow_zero,one_mul] using ih _ h (h.trans hi) x)
      simpa only [sub_zero,one_mul,raw] using c
    have g:= o.prior (o.par i) (by omega) (h.trans hi)
    have dd : o.depth i / 2 = o.depth (o.par (o.par i)) / 2 + 1:= by
      rw [d,o.inc _ (by omega) (h.trans hi)]; omega
    have eq : w.rel o B i = (1-w.δ)*w.rel o B (o.par (o.par i)):= by
      unfold rel; rw [dd,pow_succ]; ring
    rw [eq]
    exact grandchild v o.par ρ w.π w.P i hi h g w.k (1/size V) w.δ _
      (one_div_pos.mpr w.pos).le w.common st w.minor
      (ih _ (g.trans h) (g.trans (h.trans hi))) y
end Window
end
end StarLocal
namespace StarLocal
open Finset SWlk SStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
theorem witness (p : Law V) (E : V → Prop) (x : V) (hx : 0 < p.p x) (ex : E x) :
    0 < SEdg.mass p.p E:= by
  unfold SEdg.mass
  exact sum_pos' (fun i _ => by split <;> simp [p.pos]) ⟨x,mem_univ _,by simpa [ex]⟩
def used (a : Tape L V):= univ.image a
omit [Fintype V] in
theorem used_iff (v : V) (a : Tape L V) (x : V) :
    x ∈ used a ↔ SEdg.hit (read v) L x a:= by
  simp only [used,mem_image,mem_univ,true_and,SEdg.hit]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,i.isLt,by simp [SWlk.read]⟩
  rintro ⟨i,hi,h⟩
  exact ⟨⟨i,hi⟩,by simpa [SWlk.read,hi] using h⟩
omit [Fintype V] in
theorem distinct (v : V) (a : Tape L V) (hc : ¬SEdg.clash (read v) L a) :
    Function.Injective a:= by
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hc ⟨j,j.isLt,i,h,by simpa [SWlk.read] using e.symm⟩).elim
  · exact Fin.ext h
  exact (hc ⟨i,i.isLt,j,h,by simpa [SWlk.read] using e⟩).elim
def after (A : Finset V) (a : Tape L V) :=
  ((A \ used a).card : ℝ) / ((univ \ used a).card : ℝ) - A.card / size V
theorem deletion (v : V) (A : Finset V) (a : Tape L V) (inj : Function.Injective a) :
    ((univ \ used a).card : ℝ) = size V - L ∧
    ((A \ used a).card : ℝ) = A.card - removed (read v) L A a:= by
  have he (S : Finset V) : ((S \ used a).card : ℝ) = S.card - ((S ∩ used a).card : ℝ):= by
    rw [show S \ used a = S \ (S ∩ used a) by ext; simp,
        card_sdiff_of_subset inter_subset_left,Nat.cast_sub (card_le_card inter_subset_left)]
  rw [he,he,univ_inter,removed,sum_boole,
      show A.filter (fun x => SEdg.hit (read v) L x a) = A ∩ used a by
        ext; simp [used_iff v]]
  simp [used,card_image_of_injective _ inj,size]
namespace Window
variable (w : Window V) (o : Order L) (v : V) (ρ : Law V)
theorem delta_le (x : V) : w.δ ≤ 1:= by
  have m:= w.pos
  have b : w.β ≤ 1:= by
    apply le_of_mul_le_mul_right _ m
    rw [one_mul]
    exact (w.deg x).trans (by exact_mod_cast card_le_univ _)
  rw [δ,div_le_iff₀ m,one_mul]
  exact (mul_le_of_le_one_right (by positivity) b).trans
    (by exact_mod_cast (w.co x x).trans (card_le_univ _))
def err (B : ℝ) (i : ℕ):= (w.rel o B i + 2*w.θ)*w.r
theorem atoms (B : ℝ) (hb : 0 ≤ B)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x) (i : ℕ) (hi : i < L) (y : V) :
    |SEdg.mass (w.raw o v ρ).p (fun a => read v i a = y) - 1/size V| ≤
      w.err o B i:= by
  have h : 0 ≤ w.rel o B i:= mul_nonneg (pow_nonneg (sub_nonneg.mpr (w.delta_le y)) _) hb
  rw [err,add_mul]
  exact (abs_sub_le _ (w.π.p y) _).trans (add_le_add
    ((w.decay o v ρ B near i hi y).trans
    (mul_le_mul_of_nonneg_left (w.capπ y) h)) (w.flat y))
theorem limit (rootCap : ∀ x, ρ.p x ≤ w.r) :
    SEdg.Cap (w.raw o v ρ).p (read v) L w.r :=
  tree_cap v o.par ρ w.N w.live w.r rootCap
    (fun x => one_div_le_one_div_of_le (mul_pos w.db w.pos) (w.deg x))
variable (rootCap : ∀ x, ρ.p x ≤ w.r) (small : SEdg.pairs L * w.r < 1)
def sample (rootCap : ∀ x, ρ.p x ≤ w.r) (small : SEdg.pairs L * w.r < 1) :=
  reject (w.raw o v ρ) (SEdg.clash (read v) L)
    (feasible _ v w.r (one_div_pos.mpr (mul_pos w.db w.pos)).le
      (w.limit o v ρ rootCap) small)
include rootCap small
theorem support (a : Tape L V) (ha : 0 < (w.sample o v ρ rootCap small).p a) :
    Function.Injective a ∧
    (∀ h : 0 < L, 0 < ρ.p (a ⟨0,h⟩)) ∧
    ∀ i < L, 0 < i → read v i a ∈ w.N (read v (o.par i) a):= by
  have good : ¬SEdg.clash (read v) L a:= by
    by_contra h
    simp [sample,reject,h] at ha
  have pos : 0 < (w.raw o v ρ).p a:= by
    by_contra! h
    have eq:= le_antisymm h ((w.raw o v ρ).pos _)
    simp [sample,reject,eq] at ha
  refine ⟨distinct v a good,?_,?_⟩
  · intro h
    have z : 0 < (marginal v (w.raw o v ρ) 0).p (a ⟨0,h⟩) :=
      witness _ _ a pos (by simp [SWlk.read,h])
    unfold raw at z
    rw [root v o.par ρ w.P h] at z
    exact z
  intro i hi hp
  have z:= witness (w.raw o v ρ)
    (fun b => read v (o.par i) b = read v (o.par i) a ∧ read v i b = read v i a)
    a pos ⟨rfl,rfl⟩
  unfold raw at z
  rw [joint v o.par ρ w.P i hi (o.prior i hp hi)] at z
  by_contra h
  simp [P,walk,uniform,h] at z
def bill (B : ℝ):= (L : ℝ)*(w.r*(SEdg.pairs L*w.r)/(1-SEdg.pairs L*w.r)) +
  ∑ i ∈ range L, w.err o B i
theorem block (B : ℝ) (hb : 0 ≤ B)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x) (hl : (L : ℝ) < size V) (A : Finset V) :
    let q:= w.sample o v ρ rootCap small
    |mean q (after (L:= L) A)| ≤ A.card*w.bill o B/(size V-L) ∧
    ∀ a, 0 < q.p a → |after A a - mean q (after A)| ≤ L/(size V-L):= by
  have dr:= test_drift (w.raw o v ρ) (read v) L A w.r (1/size V) (w.err o B)
    (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rootCap) small
    (feasible _ _ _ (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rootCap) small)
    (fun x _ i hi => w.atoms o v ρ B hb near i hi x)
  refine normalized _ _ (removed (read v) L A) _ _ (A.card/size V) _
    hl (by positivity) ?_ (fun a _ => removed_range _ _ _ _) ?_
  · intro a ha
    obtain ⟨u,t⟩ := deletion v A a (w.support o v ρ rootCap small a ha).1
    unfold after
    rw [u,t,mul_div_cancel₀ _ w.pos.ne']
  simpa only [mul_one_div,bill,sample] using dr
theorem retention (B : ℝ) (hb : 0 ≤ B)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x) (x y : V) (ne : x ≠ y) :
    |SEdg.mass (w.sample o v ρ rootCap small).p
      (fun a => x ∉ used a ∧ y ∉ used a) - ((size V-L)/size V)^2| ≤
      2*w.bill o B + max ((L : ℝ)^2*w.r^2/(1-SEdg.pairs L*w.r))
      ((L*(1/size V))^2):= by
  unfold sample
  simp only [accepted_law,used_iff v]
  exact SEdg.untouched (w.raw o v ρ).pos (w.raw o v ρ).total
    (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rootCap) small x y ne
    _ w.pos _ (fun i h => w.atoms o v ρ B hb near i h x)
    (fun i h => w.atoms o v ρ B hb near i h y)
end Window
end
end StarLocal
namespace SHst
open StarLocal SWlk SStop Finset
open scoped Classical
noncomputable section
local instance (priority:= 2100) freeEq {V : Type} : DecidableEq V:= fun x y => Classical.propDecidable (x = y)
variable {H S I : Type}
def part (W A : Finset H):= W.attach.filter (fun x => x.val ∈ A)
theorem count (W A : Finset H) : (part W A).card = (W ∩ A).card:= by
  unfold part
  rw [filter_attach (fun x => x ∈ A) W,card_map,card_attach]
  congr 1
def frac (W A : Finset H):= ((W ∩ A).card : ℝ) / W.card
def test (J : H → Finset H) : H ⊕ (H × H) → Finset H
| .inl x => J x
| .inr (x,y) => J x ∩ J y
def nearGraph (W : Finset H) (J : H → Finset H) (x : W):= part W (J x.val)
theorem adj (W : Finset H) (J : H → Finset H) (x y : W) :
    y ∈ nearGraph W J x ↔ y.val ∈ J x.val:= by simp [nearGraph,part]
theorem tests (W : Finset H) (J : H → Finset H)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (ref : H ⊕ (H × H) → ℝ) (D β u B : ℝ) (k : ℕ)
    (pos : 0 < (W.card : ℝ)) (db : 0 < β) (low : β ≤ D-(u+B))
    (base : ∀ x, |ref (.inl x) - D| ≤ u)
    (code : ∀ x y, (k : ℝ) ≤ (ref (.inr (x,y))-B)*W.card)
    (ok : ∀ i, |frac W (test J i) - ref i| ≤ B) :
    (∃ w : Window W, w.N = nearGraph W J ∧ w.D = D ∧ w.θ = u+B ∧
      w.β = β ∧ w.k = k) ∧
    ∀ a : H, β * size W ≤ ((part W (J a)).card : ℝ):= by
  have m : size W = (W.card : ℝ):= by simp [size]
  have e (x : H) : |((part W (J x)).card : ℝ) - D*size W| ≤ (u+B)*size W:= by
    have h:= (abs_sub_le (frac W (J x)) (ref (.inl x)) D).trans
      (add_le_add (ok (.inl x)) (base x))
    have a:= mul_le_mul_of_nonneg_right h pos.le
    rw [count,m]
    unfold frac at a
    rw [show ((W ∩ J x).card : ℝ) - D*W.card =
       (((W ∩ J x).card : ℝ) / W.card - D)*W.card by
          rw [sub_mul,div_mul_cancel₀ _ pos.ne'],abs_mul,abs_of_pos pos,add_comm u]
    exact a
  refine ⟨⟨⟨nearGraph W J,?_,β,D,u+B,k,m.symm ▸ pos,db,low,fun x => e x.val,?_⟩,
    rfl,rfl,rfl,rfl,rfl⟩,fun a => ?_⟩
  · intro x y
    rw [adj,adj,sym]
  · intro x y
    have he : nearGraph W J x ∩ nearGraph W J y = part W (J x.val ∩ J y.val):= by
      ext; simp [nearGraph,part]
    have cf:= congrArg Finset.card he
    rw [count] at cf
    refine le_trans ?_ (le_of_eq cf.symm)
    have h:= (abs_le.mp (ok (.inr (x.val,y.val)))).1
    change -B ≤ frac W (J x.val ∩ J y.val) - _ at h
    have h' : ref (.inr (x.val,y.val)) - B ≤ frac W (J x.val ∩ J y.val):= by linarith
    exact_mod_cast (code x.val y.val).trans ((le_div_iff₀ pos).mp h')
  have a' := (abs_le.mp (e a)).1
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ size W by rw [m]; exact pos.le)]
variable {L : ℕ}
def erase (W : Finset H) (a : Tape L W) :=
  (univ \ used a).image (fun x : W => x.val)
theorem erase_eq (W : Finset H) (a : Tape L W) :
    erase W a = W \ (used a).image (fun x : W => x.val):= by
  unfold erase
  rw [image_sdiff _ _ Subtype.val_injective]
  congr 1
  ext x
  exact ⟨fun h => by obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact y.property,
    fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩
theorem update (W A : Finset H) (a : Tape L W) :
    frac (erase W a) A - frac W A = after (part W A) a:= by
  have eq : erase W a ∩ A =
      (part W A \ used a).image (fun x : W => x.val):= by
    ext x
    simp only [erase,mem_inter,mem_image,mem_sdiff,mem_univ,true_and,part,
      mem_filter,mem_attach]
    constructor
    · rintro ⟨⟨y,u,rfl⟩,v⟩
      exact ⟨y,⟨v,u⟩,rfl⟩
    rintro ⟨y,⟨v,u⟩,rfl⟩
    exact ⟨⟨y,u,rfl⟩,v⟩
  simp only [frac,eq,after,card_image_of_injective _ Subtype.val_injective,
    count,size,Fintype.card_coe]
  rw [erase,card_image_of_injective _ Subtype.val_injective]
theorem link (J : H → Finset H) (W : Finset H) (x : H) (h : (part W (J x)).Nonempty)
    (y : W) (hy : 0 < (uniform _ h).p y) : y.val ∈ J x:= by
  by_contra no
  simp [uniform,part,no] at hy
end
end SHst
namespace SRun
open SHst StarLocal SWlk SStop Finset
open scoped Classical
noncomputable section
variable {S V H I : Type} [Fintype S] [Fintype V]
def push (p : Law V) (f : V → S) : Law S where
  p s:= SEdg.mass p.p (fun v => f v = s)
  pos _:= SEdg.nonneg p.pos _
  total:= by
    unfold SEdg.mass
    rw [sum_comm]
    simp [p.total]
theorem pushmean (p : Law V) (f : V → S) (g : S → ℝ) :
    mean (push p f) g = mean p (fun v => g (f v)):= by
  simp only [mean,push,SEdg.mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp
theorem preimage (p : Law V) (f : V → S) (s : S) (hs : 0 < (push p f).p s) :
    ∃ v, 0 < p.p v ∧ f v = s:= by
  obtain ⟨v,h⟩ := positive_term _ (show 0 < ∑ v, if f v = s then p.p v else 0 from hs)
  split at h
  · exact ⟨v,h,by assumption⟩
  exact False.elim (by linarith)
structure Move (W : S → Finset H) (s : S) where
  L : ℕ
  o : Window.Order L
  w : Window (W s)
  v : W s
  ρ : Law (W s)
  cap : ∀ x, ρ.p x ≤ w.r
  small : SEdg.pairs L * w.r < 1
  spare : (L : ℝ) < size (W s)
  B : ℝ
  bpos : 0 ≤ B
  start : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x
  next : Tape L (W s) → S
  free : ∀ a, 0 < (w.sample o v ρ cap small).p a → W (next a) = erase (W s) a
namespace Move
variable {W : S → Finset H} {s : S} (m : Move W s)
def q:= m.w.sample m.o m.v m.ρ m.cap m.small
def step:= push m.q m.next
def toll:= size (W s)*m.w.bill m.o m.B / (size (W s)-m.L)
def noise:= (m.L : ℝ)/(size (W s)-m.L)
theorem drift (A : Finset H) (a : ℝ) :
    let g:= fun t => (frac (W t) A-a) - (frac (W s) A-a)
    |mean m.step g| ≤ m.toll ∧
    ∀ t, 0 < m.step.p t → |g t - mean m.step g| ≤ m.noise:= by
  intro g
  have eq (x) (hx : 0 < m.q.p x) : g (m.next x) = after (part (W s) A) x:= by
    unfold g
    rw [m.free x hx,sub_sub_sub_cancel_right,update]
  have me : mean m.step g = mean m.q (after (part (W s) A)):= by
    rw [step,pushmean]
    apply sum_congr rfl
    intro x _
    rcases (m.q.pos x).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact congrArg (m.q.p x * ·) (eq x h)
  have z:= m.w.block m.o m.v m.ρ m.cap m.small m.B m.bpos m.start m.spare (part (W s) A)
  rw [me]
  constructor
  · have p:= sub_pos.mpr m.spare
    have cost : 0 ≤ m.w.bill m.o m.B:= by
      have e:= (m.w.block m.o m.v m.ρ m.cap m.small m.B m.bpos m.start m.spare univ).1
      have t:= (abs_nonneg _).trans e
      rw [le_div_iff₀ p,zero_mul,card_univ] at t
      exact nonneg_of_mul_nonneg_right t m.w.pos
    exact z.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_univ _) cost) p.le)
  intro t ht
  obtain ⟨x,hx,rfl⟩ := preimage m.q m.next t ht
  rw [eq x hx]
  exact z.2 x hx
end Move
variable (W : S → Finset H) (T : I → Finset H) (ref : I → ℝ) (R : S → ℝ)
  (M : ℕ → (s : S) → Option (Move W s))
def process (j : ℕ) (s : S) : Law S :=
  match M j s with
  | none => pureLaw s
  | some m => m.step
end
end SRun
namespace StarPairs
open SWlk SStop Finset
open scoped Classical
noncomputable section
variable {S V I : Type} [Fintype S] [Fintype V]
  (K : ℕ → S → Law V) (U : ℕ → S → V → S)
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S) (keep : S → Prop)
def alive:= univ.filter (fun s => keep s ∧ ¬bad Y R s)
def stay (j : ℕ) (s : S):= SEdg.mass (K j s).p (fun v => keep (U j s v))
def loss (j : ℕ):= ∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s *
  SEdg.mass (K j s).p (fun v => keep (U j s v) ∧ bad Y R (U j s v))
def liveMass (j : ℕ):= ∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s
theorem total (j : ℕ) : liveMass K U Y R s₀ keep j ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
    (stopped K U Y R s₀ j).pos s).trans_eq (stopped K U Y R s₀ j).total
theorem start (h : keep s₀) (g : ¬bad Y R s₀) : liveMass K U Y R s₀ keep 0 = 1:= by
  simp [liveMass,alive,stopped,run,pureLaw,h,g]
theorem losses (j : ℕ) :
    0 ≤ loss K U Y R s₀ keep j ∧ loss K U Y R s₀ keep j ≤ incoming K U Y R s₀ j:= by
  let p:= stopped K U Y R s₀ j
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (p.pos _) (SEdg.nonneg (K j s).pos _)
  rw [loss,alive,sum_filter]
  apply sum_le_sum
  intro s _
  by_cases b : bad Y R s
  · simp [b]
  simp only [b,if_false,not_false_eq_true,and_true]
  rw [← mass_mean]
  split
  · exact mul_le_mul_of_nonneg_left (SEdg.mono (K j s).pos (fun _ h => h.2)) (p.pos s)
  exact mul_nonneg (p.pos _) (SEdg.nonneg (K j s).pos _)
theorem recurrence (j : ℕ)
    (closed : ∀ s v, 0 < (K j s).p v → keep (U j s v) → keep s) :
    liveMass K U Y R s₀ keep (j+1) =
      (∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s * stay K U keep j s) -
       loss K U Y R s₀ keep j:= by
  have eq : liveMass K U Y R s₀ keep (j+1) =
      SEdg.mass (stopped K U Y R s₀ (j+1)).p (fun s => keep s ∧ ¬bad Y R s):= by
    rw [liveMass,alive,sum_filter]; unfold SEdg.mass; apply sum_congr rfl; intro s _; by_cases z : keep s ∧ ¬bad Y R s <;> simp [z]
  rw [eq,mass_mean,stopped,evolve,loss,← sum_sub_distrib,alive,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases b : bad Y R s
  · simp [stop,b,mean_const]
  simp only [stop,b,if_false,not_false_eq_true,and_true]
  have mm : mean (K j s) (fun v => if keep (U j s v) ∧ ¬bad Y R (U j s v) then (1:ℝ) else 0) =
      SEdg.mass (K j s).p (fun v => keep (U j s v) ∧ ¬bad Y R (U j s v)):= by
    simp only [mean,SEdg.mass]; apply sum_congr rfl; intro v _
    by_cases z : keep (U j s v) ∧ ¬bad Y R (U j s v) <;> simp [z]
  rw [mm]
  by_cases h : keep s
  · rw [if_pos h,← mul_sub,stay,← SEdg.split_mass (K j s).p
        (fun v => bad Y R (U j s v)) (fun v => keep (U j s v)),add_sub_cancel_right]
    rfl
  rw [if_neg h]
  apply mul_eq_zero_of_right
  unfold SEdg.mass
  apply sum_eq_zero
  intro v _
  split
  · rename_i e
    exact le_antisymm (le_of_not_gt fun hp => h (closed s v hp e.1)) ((K j s).pos _)
  rfl
end
end StarPairs
namespace StarMasks
open Finset SWlk
open scoped Classical
noncomputable section
variable {H : Type} [Fintype H] [Fintype (Equiv.Perm H)]
end
end StarMasks
namespace StarBudget
open StarLocal SRun SWlk Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (w : Window V) (o : Window.Order L)
variable {S H : Type} {W : S → Finset H} {s : S} (m : Move W s)
theorem directed (v : V) (ρ : Law V) (B : ℝ)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x)
    (rc : ∀ x, ρ.p x ≤ w.r) (small : SEdg.pairs L*w.r < 1)
    (hd : 0 < w.D) (x y : V) (ne : x ≠ y) (edge : y ∈ w.N x)
    (i : ℕ) (hi : i < L) (hp : 0 < i) :
    |SEdg.mass (w.sample o v ρ rc small).p
      (fun a => read v (o.par i) a = x ∧ read v i a = y) - 1/(w.D * size V^2)| ≤
    w.r^2*(SEdg.pairs L*w.r)/(1-SEdg.pairs L*w.r) +
    (w.rel o B (o.par i) + w.θ/w.D)/vol w.N:= by
  have l:= o.prior i hp hi
  have h:= w.decay o v ρ B near _ (l.trans hi) x
  have z : |vol w.N-w.D*size V^2| ≤ w.θ/w.D*(w.D*size V^2):= by
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']; exact w.volume.2.2
  have hv:= w.pos
  have f:= SEdg.raw_edge _ _ _ _ _ _ _ w.vpos (mul_pos hd (pow_pos hv 2))
    (flow w.N w.live w.vpos x y edge) ((w.P x).pos y) h z
  rw [Window.sample,accepted_law]
  have c:= SEdg.edge_after_rejection (w.raw o v ρ).pos (w.raw o v ρ).total
    (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rc) small
    (o.par i) i (l.trans hi) hi l.ne x y ne
  refine (abs_sub_le _ _ _).trans (add_le_add c ?_)
  unfold Window.raw
  rw [joint v o.par ρ w.P i hi l]
  exact f
end
end StarBudget
namespace StarTree
open StarLocal SWlk Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (o : Window.Order L) (v x y : V)
end
end StarTree
namespace SSt
open SRun StarLocal SHst SWlk Finset
open scoped Classical
noncomputable section
variable {H : Type} {n L : ℕ}
abbrev State (n : ℕ) (H : Type):= Fin (n+1) × Finset H × (Fin n → H)
def pool (s : State n H):= s.2.1
def place (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s)) (u : Fin n) : H :=
  if h : ∃ i, b i = u then (a h.choose).val else s.2.2 u
def grow (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n) (a : Tape L (pool s)) :
    State n H:= (⟨s.1.val+1,by omega⟩,erase (pool s) a,place s b a)
variable (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s))
theorem newLabel (i : Fin L) : place s b a (b i) = (a i).val:= by
  have e : ∃ j, b j = b i:= ⟨i,rfl⟩
  rw [place,dif_pos e,b.injective e.choose_spec]
theorem oldLabel (u : Fin n) (h : u ∉ univ.image b) :
    place s b a u = s.2.2 u:= by
  simp only [mem_image,mem_univ,true_and] at h
  rw [place,dif_neg h]
theorem preserve (D : Finset (Fin n)) (old : Set.InjOn s.2.2 ↑D)
    (free : ∀ i ∈ D, s.2.2 i ∉ pool s)
    (fresh : Disjoint D (univ.image b)) (good : Function.Injective a) :
    Set.InjOn (place s b a) ↑(D ∪ univ.image b) ∧
    ∀ i ∈ D ∪ univ.image b, place s b a i ∉ erase (pool s) a:= by
  have prev (i) (h : i ∈ D):= oldLabel s b a i (disjoint_left.mp fresh h)
  constructor
  · intro i hi j hj e
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · rw [prev _ u,prev _ v] at e
      exact old u v e
    · obtain ⟨y,_,rfl⟩ := mem_image.mp v
      rw [prev _ u,newLabel] at e
      exact (free _ u (e.symm ▸ (a y).property)).elim
    · obtain ⟨x,_,rfl⟩ := mem_image.mp u
      rw [prev _ v,newLabel] at e
      exact (free _ v (e ▸ (a x).property)).elim
    obtain ⟨x,_,rfl⟩ := mem_image.mp u
    obtain ⟨y,_,rfl⟩ := mem_image.mp v
    rw [newLabel,newLabel] at e
    exact congrArg b (good (Subtype.ext e))
  intro i hi h
  rw [erase_eq] at h
  rcases mem_union.mp hi with u|u
  · rw [prev _ u] at h
    exact free _ u (mem_sdiff.mp h).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  rw [newLabel] at h
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨a x, by
    rw [used_iff (a x)]
    exact ⟨x,x.isLt,by simp [SWlk.read]⟩,rfl⟩)
def beginLaw (s : State n H) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n))
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ)) :
    Law (pool s) :=
  match external with
  | none => w.π
  | some i => uniform (part (pool s) (J (s.2.2 i)))
      (w.external _ (ok (s.2.2 i))).choose
def make (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n)
    (o : Window.Order L) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (small : SEdg.pairs L*w.r < 1) (spare : (L : ℝ) < size (pool s)) :
    Move pool s where
  L:= L
  o:= o
  w:= w
  v:= v
  ρ:= beginLaw s J w external ok
  cap:= by
    cases external with
    | none => exact w.capπ
    | some i => exact (w.external _ (ok (s.2.2 i))).choose_spec
  small:= small
  spare:= spare
  B:= if external = none then 0 else 1/w.β^2
  bpos:= by split <;> positivity
  start:= by
    cases external with
    | none => simp [beginLaw]
    | some i =>
      simp only [reduceCtorEq,if_false]
      exact w.seed _ (w.external _ (ok (s.2.2 i))).choose_spec
  next:= grow s t b
  free:= fun _ _ => rfl
theorem realizes (t : s.1.val < n) (o : Window.Order L) (J : H → Finset H)
    (w : Window (pool s)) (host : w.N = nearGraph (pool s) J)
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (small : SEdg.pairs L*w.r < 1) (spare : (L : ℝ) < size (pool s))
    (ha : 0 < (make s t b o J w external v ok small spare).q.p a) :
    Function.Injective a ∧
    (∀ i : Fin L, ∀ h : 0 < i.val,
      place s b a (b i) ∈ J (place s b a (b ⟨o.par i,(o.prior _ h i.isLt).trans i.isLt⟩))) ∧
    (∀ j, external = some j → ∀ h : 0 < L, place s b a (b ⟨0,h⟩) ∈ J (s.2.2 j)):= by
  let m:= make s t b o J w external v ok small spare
  have z:= w.support o v (beginLaw s J w external ok) m.cap small a ha
  refine ⟨z.1,?_,?_⟩
  · intro i h
    have e:= z.2.2 i i.isLt h
    rw [host,adj] at e
    rw [newLabel,newLabel]
    simpa [SWlk.read,(o.prior _ h i.isLt).trans i.isLt] using e
  intro j hj l
  subst external
  rw [newLabel]
  exact link J (pool s) (s.2.2 j) (w.external _ (ok (s.2.2 j))).choose (a ⟨0,l⟩) (z.2.1 l)
end
end SSt
namespace StarBridge
open SRun StarLocal SHst SWlk SStop StarPairs Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S} (m : Move W s)
theorem shrinks (t : S) (h : 0 < m.step.p t) : W t ⊆ W s:= by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  rw [m.free a ha,erase_eq]
  exact sdiff_subset
omit [Fintype S] in
theorem avoids (x : W s) (a : Tape m.L (W s)) (ha : 0 < m.q.p a) :
    x.val ∈ W (m.next a) ↔ x ∉ used a:= by
  rw [m.free a ha,erase_eq,mem_sdiff,and_iff_right x.property]
  apply not_congr
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    have id : u = x:= Subtype.ext e
    exact id ▸ hu
  intro h
  exact mem_image.mpr ⟨x,h,rfl⟩
theorem stays (x y : W s) (ne : x ≠ y) :
    |SEdg.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) -
      ((size (W s)-m.L)/size (W s))^2| ≤
      2*m.w.bill m.o m.B + max ((m.L : ℝ)^2*m.w.r^2/(1-SEdg.pairs m.L*m.w.r))
      ((m.L*(1/size (W s)))^2):= by
  have eq : SEdg.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) =
      SEdg.mass m.q.p (fun a => x ∉ used a ∧ y ∉ used a):= by
    rw [mass_mean,mass_mean,Move.step,pushmean]
    apply sum_congr rfl
    intro a _
    rcases (m.q.pos a).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    simp only [avoids m x a h,avoids m y a h]
    by_cases z : x ∉ used a ∧ y ∉ used a <;> simp [z]
  rw [eq]
  exact m.w.retention m.o m.v m.ρ m.cap m.small m.B m.bpos m.start x y ne
variable {I V : Type} [Fintype V] (K : ℕ → S → Law V) (U : ℕ → S → V → S)
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S) (keep : S → Prop)
def support (j : ℕ):= (alive Y R keep).filter fun a => 0 < (stopped K U Y R s₀ j).p a
theorem restrictSum (j : ℕ) (g : S → ℝ) :
    (∑ a ∈ alive Y R keep, (stopped K U Y R s₀ j).p a * g a) =
      ∑ a ∈ support K U Y R s₀ keep j, (stopped K U Y R s₀ j).p a * g a:= by
  symm
  apply sum_subset (filter_subset _ _)
  intro a h hn
  have e:= le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨h,hp⟩)))
    ((stopped K U Y R s₀ j).pos a)
  rw [e,zero_mul]
theorem supportSum (j : ℕ) : liveMass K U Y R s₀ keep j =
    ∑ a ∈ support K U Y R s₀ keep j, (stopped K U Y R s₀ j).p a:= by
  simpa only [mul_one,liveMass] using restrictSum K U Y R s₀ keep j (fun _ => 1)
end
end StarBridge
noncomputable section
namespace Cap08
open StarLocal SWlk SStop SRun StarBridge StarPairs Finset
open scoped Classical
variable {S H I : Type} [Fintype S] {W : S → Finset H} {s : S}
variable (K : ℕ → S → Law S) (Y : I → S → ℝ) (R : S → ℝ) (z : S)
def go (_ : ℕ) (_ t : S):= t
abbrev dist:= stopped K go Y R z
abbrev aliveAt (A : S → Prop):= support K go Y R z A
theorem profile (A : S → Prop) (n h : ℕ) (m e : ℕ → ℝ)
    (init : A z) (safe : ¬bad Y R z)
    (back : ∀ j < n, ∀ a b, 0 < (K j a).p b → A b → A a)
    (pos : ∀ j ≤ n, 0 < m j) (dec : ∀ j < n, m (j+1) ≤ m j)
    (ep : ∀ j < n, 0 ≤ e j)
    (ret : ∀ j < n, ∀ a ∈ aliveAt K Y R z A j,
      |SEdg.mass (K j a).p A - (m (j+1)/m j)^h| ≤ e j) :
    |liveMass K go Y R z A n - (m n / m 0)^h| ≤
      (∑ j ∈ range n, e j) + SEdg.mass (dist K Y R z n).p (bad Y R):= by
  rw [dist,first_exit,if_neg safe,zero_add,← sum_add_distrib]
  apply SEdg.track n _ (fun i => (m i / m 0)^h)
    (fun i => (m (i+1)/m i)^h) _
  · rw [StarPairs.start K go Y R z A init safe,div_self (pos 0 (Nat.zero_le n)).ne',one_pow]
  · intro j hj
    rw [recurrence K go Y R z A j (back j hj),restrictSum,supportSum]
    have mass:= (supportSum K go Y R z A j).symm.le.trans (StarPairs.total K go Y R z A j)
    have a:= (SEdg.weighted _ _ _ _ _ (fun u _ => (dist K Y R z j).pos u)
      (ret j hj)).trans (mul_le_of_le_one_left (ep j hj) mass)
    have b:= losses K go Y R z A j
    change |(∑ u ∈ aliveAt K Y R z A j, (dist K Y R z j).p u *
      stay K go A j u) - _| ≤ _ at a
    rw [abs_le] at a ⊢
    unfold aliveAt dist at a
    constructor <;> linarith
  · intro j hj
    rw [← mul_pow]
    congr 1
    have:= pos j hj.le
    field_simp
  intro j hj
  have p:= pos j hj.le
  have q:= div_nonneg (pos _ hj).le p.le
  exact ⟨pow_nonneg q _,pow_le_one₀ q ((div_le_one p).mpr (dec j hj))⟩
end Cap08
end
noncomputable section
namespace Cap08
open StarLocal SWlk SStop SRun StarBridge StarPairs Finset
open scoped Classical
variable {S H I : Type} [Fintype S] (W : S → Finset H)
  (M : ℕ → (s : S) → Option (Move W s)) (Y : I → S → ℝ) (R : S → ℝ) (z : S)
theorem decrease (j : ℕ) (s t : S) (h : 0 < (process W M j s).p t) : W t ⊆ W s:= by
  cases hm : M j s with
  | none =>
    by_cases e : s = t
    · rw [e]
    simp [process,hm,pureLaw,e] at h
  | some a =>
    exact shrinks a t (by simpa only [process,hm] using h)
def jointCost {s : S} (a : Move W s) :=
  2*a.w.bill a.o a.B + max ((a.L : ℝ)^2*a.w.r^2/(1-SEdg.pairs a.L*a.w.r))
    ((a.L*(1/size (W s)))^2)
structure Schedule (n : ℕ) (m e : ℕ → ℝ) : Prop where
  good : ¬bad Y R z
  pos : ∀ j ≤ n, 0 < m j
  dec : ∀ j < n, m (j+1) ≤ m j
  cost : ∀ j < n, 0 ≤ e j
  move : ∀ j < n, ∀ s, ¬bad Y R s → 0 < (dist (process W M) Y R z j).p s →
    ∃ a : Move W s, M j s = some a ∧ size (W s) = m j ∧
      size (W s)-a.L = m (j+1) ∧ a.w.bill a.o a.B ≤ e j ∧ jointCost W a ≤ e j
variable {W M Y R z} {n : ℕ} {m e : ℕ → ℝ}
theorem readAlive (y : I → S → ℝ) (r : S → ℝ) (A : S → Prop) (s : S) (hs : s ∈ alive y r A) :
    s ∈ (univ : Finset S) ∧ (A s ∧ ¬bad y r s):= mem_filter.mp hs
theorem Schedule.pair (b : Schedule W M Y R z n m e) (x y : H)
    (hx : x ∈ W z) (hy : y ∈ W z) (ne : x ≠ y) :
    |liveMass (process W M) go Y R z (fun s => x ∈ W s ∧ y ∈ W s) n - (m n / m 0)^2| ≤
      (∑ j ∈ range n, e j) + SEdg.mass (dist (process W M) Y R z n).p (bad Y R):= by
  refine profile _ _ _ _ _ n 2 m e ⟨hx,hy⟩ b.good
    (fun j _ s t h p => ⟨decrease W M j s t h p.1,decrease W M j s t h p.2⟩)
    b.pos b.dec b.cost ?_
  intro j hj s hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  obtain ⟨⟨h₃,h₄⟩,hg⟩ := (readAlive _ _ _ _ hs).2
  obtain ⟨a,ha,h₁,h₂,_,c⟩ := b.move j hj s hg hp
  simp only [process,ha,← h₁,← h₂]
  exact (stays a ⟨x,h₃⟩ ⟨y,h₄⟩ (fun h => ne (congrArg Subtype.val h))).trans c
theorem Schedule.initialSegment (b : Schedule W M Y R z n m e) (j : ℕ) (hj : j ≤ n) :
    Schedule W M Y R z j m e :=
  ⟨b.good,fun i h => b.pos i (h.trans hj),fun i h => b.dec i (h.trans_le hj),
   fun i h => b.cost i (h.trans_le hj),fun i h => b.move i (h.trans_le hj)⟩
def vertexCost {s : S} (a : Move W s) (i : ℕ) :=
  a.w.r*(SEdg.pairs a.L*a.w.r)/(1-SEdg.pairs a.L*a.w.r) + a.w.err a.o a.B i
def arcCost {s : S} (a : Move W s) (i : ℕ) :=
  a.w.r^2*(SEdg.pairs a.L*a.w.r)/(1-SEdg.pairs a.L*a.w.r) +
  (a.w.rel a.o a.B (a.o.par i) + a.w.θ/a.w.D)/vol a.w.N
omit [Fintype S] in
theorem localVertex {s : S} (a : Move W s) (i : ℕ) (hi : i < a.L) (x : W s) :
    |SEdg.mass a.q.p (fun t => read a.v i t = x) - 1/size (W s)| ≤ vertexCost a i:= by
  rw [Move.q,Window.sample,accepted_law]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_
    (a.w.atoms a.o a.v a.ρ a.B a.bpos a.start i hi x))
  exact SEdg.one_after_rejection (a.w.raw a.o a.v a.ρ).pos
    (a.w.raw a.o a.v a.ρ).total (one_div_pos.mpr (mul_pos a.w.db a.w.pos)).le
    (a.w.limit a.o a.v a.ρ a.cap) a.small i hi x
end Cap08
end
noncomputable section
namespace Cap08
open StarLocal SWlk SStop SRun SHst Finset
open scoped Classical
variable {S H : Type} {W : S → Finset H} {s : S} (a : Move W s)
def countMark (A : Finset ℕ) (C : Finset (W s)) (t : Tape a.L (W s)) :=
  ∑ i ∈ A, ∑ x ∈ C, if read a.v i t = x then (1:ℝ) else 0
theorem countRange (A : Finset ℕ) (C : Finset (W s)) (t : Tape a.L (W s)) :
    countMark a A C t ∈ Set.Icc (0:ℝ) A.card:= by
  simp only [countMark,sum_ite_eq]
  constructor
  · exact sum_nonneg fun _ _ => by split <;> simp
  simpa using (sum_le_sum (s:= A) (f:= fun i =>
    if read a.v i t ∈ C then (1:ℝ) else 0) (g:= fun _ => (1:ℝ))
    (fun _ _ => by split <;> simp))
theorem markMean (A : Finset ℕ) (hA : A ⊆ range a.L) (C : Finset (W s)) :
    |mean a.q (countMark a A C) - A.card * (C.card / size (W s))| ≤
      C.card * a.w.bill a.o a.B:= by
  have sum : mean a.q (countMark a A C) =
      ∑ i ∈ A, ∑ x ∈ C, SEdg.mass a.q.p (fun t => read a.v i t = x):= by
    simp only [mass_mean,mean,countMark,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intros; rw [sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro t _
    split_ifs <;> rfl
  have eq : (A.card : ℝ)*(C.card / size (W s)) =
      ∑ _i ∈ A, ∑ _x ∈ C, 1/size (W s):= by simp only [sum_const,nsmul_eq_mul]; ring
  rw [sum,eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ A, (C.card:ℝ)*vertexCost a i:= by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
        localVertex a i (mem_range.mp (hA hi)) x)
    _ ≤ _:= by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have eq' : a.w.bill a.o a.B = ∑ i ∈ range a.L, vertexCost a i:= by
        simp only [vertexCost,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Window.bill]
      rw [eq']
      refine sum_le_sum_of_subset_of_nonneg hA ?_
      intro i hi _
      exact (abs_nonneg _).trans (localVertex a i (mem_range.mp hi) a.v)
theorem markNoise (A : Finset ℕ) (C : Finset (W s)) (t : Tape a.L (W s)) :
    |countMark a A C t - mean a.q (countMark a A C)| ≤ A.card:= by
  have h:= countRange a A C t
  have l : 0 ≤ mean a.q (countMark a A C) :=
    sum_nonneg fun v _ => mul_nonneg (a.q.pos _) (countRange a A C v).1
  have u : mean a.q (countMark a A C) ≤ A.card:= by
    conv_rhs => rw [← mean_const a.q (A.card:ℝ)]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (countRange a A C v).2 (a.q.pos v)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]
variable [Fintype S]
theorem compensated (A : Finset ℕ) (hA : A ⊆ range a.L) (T : Finset H)
    (r : ℝ) (hr : 0 ≤ r) (Y : S → ℝ)
    (update : ∀ t, 0 < a.q.p t →
      Y (a.next t)-Y s = countMark a A (part (W s) T) t -
        A.card * frac (W s) T + r*(frac (W (a.next t)) T - frac (W s) T)) :
    let g:= fun b => Y b-Y s
    |mean a.step g| ≤ (part (W s) T).card*a.w.bill a.o a.B + r*a.toll ∧
    ∀ b, 0 < a.step.p b → |g b - mean a.step g| ≤ A.card + r*a.noise:= by
  intro g
  let f:= fun b => frac (W b) T - frac (W s) T
  let C:= part (W s) T
  let k:= (A.card:ℝ)*frac (W s) T
  have drift : |mean a.step f| ≤ a.toll ∧
      ∀ t, 0 < a.step.p t → |f t - mean a.step f| ≤ a.noise:= by
    simpa only [sub_zero,f] using a.drift T 0
  have eq : mean a.step g = mean a.q (countMark a A C) - k + r*mean a.step f:= by
    rw [Move.step,pushmean,pushmean]
    conv_rhs => lhs; rhs; rw [← mean_const a.q k]
    simp only [mean,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases (a.q.pos t).eq_or_lt with e|e
    · simp [← e]
    dsimp only [g,k,f,C]
    rw [update t e]; ring
  rw [eq]
  constructor
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · have h:= markMean a A hA C
      simpa only [k,SHst.frac,C,SHst.count,StarLocal.size,Fintype.card_coe] using h
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left drift.1 hr
  intro b hb
  have z:= drift.2 b hb
  obtain ⟨t,ht,rfl⟩ := preimage a.q a.next b hb
  have id : g (a.next t) - (mean a.q (countMark a A C) - k + r*mean a.step f) =
      countMark a A C t - mean a.q (countMark a A C) + r*(f (a.next t)-mean a.step f):= by
    unfold g; rw [update t ht]; dsimp only [k,f,C]; ring
  rw [id]
  apply (abs_add_le _ _).trans
  refine add_le_add (markNoise a A C t) ?_
  rw [abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left z hr
end Cap08
end
noncomputable section
namespace Cap08
open SWlk SStop Cap05 Finset
open scoped Classical
variable {S V I : Type} [Fintype S] [Fintype V]
def excess (x r u c : ℝ):= max 0 ((x-r+u)/c)
theorem excessStep (x y r t u c a : ℝ) (m : ℕ) (hc : 0 < c)
    (dr : a ≤ t-r) (bd : |y-x-a| ≤ c) :
    potential (excess y t u c) m ≤ potential (excess x r u c) (m+1) +
      slope (excess x r u c) m * ((y-x-a)/c):= by
  have ab : |(y-x-a)/c| ≤ 1:= by rw [abs_div,abs_of_pos hc]; exact (div_le_one hc).mpr bd
  refine le_trans ?_ (sixthStep _ _ _ (by simpa using pow_le_pow_left₀ (abs_nonneg _) ab 2))
  have w : excess y t u c ≤ |excess x r u c + (y-x-a)/c| := by
    apply max_le (abs_nonneg _)
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (add_le_add_left (le_max_right 0 ((x-r+u)/c)) ((y-x-a)/c))
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hc.le
    linarith
  have hh:= pow_le_pow_left₀ (le_max_left (0:ℝ) ((y-t+u)/c)) w 2
  rw [sq_abs] at hh
  unfold potential
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left hh _) 3
theorem avgStep (p : Law V) (X T : V → ℝ) (x r u c : ℝ) (m : ℕ) (hc : 0 < c)
    (dr : ∀ v, 0 < p.p v → mean p (fun w => X w-x) ≤ T v-r)
    (bd : ∀ v, 0 < p.p v → |X v-x-mean p (fun w => X w-x)| ≤ c) :
    mean p (fun v => potential (excess (X v) (T v) u c) m) ≤
      potential (excess x r u c) (m+1):= by
  let a:= mean p (fun w => X w-x)
  let g:= slope (excess x r u c) m
  let b:= potential (excess x r u c) (m+1)
  calc
    _ ≤ ∑ v, p.p v * (b + g * ((X v-x-a)/c)):= by
      apply sum_le_sum
      intro v _
      rcases (p.pos v).eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (excessStep _ _ _ _ _ _ _ _ hc (dr v h) (bd v h)) h.le
    _ = b:= by
      simp only [mul_add, sum_add_distrib, ← sum_mul, p.total, one_mul]
      have z : ∑ v, p.p v * (X v-x-a) = 0:= by
        simp only [mul_sub (p.p _) (_-_) a, sum_sub_distrib, ← sum_mul,p.total,one_mul]
        exact sub_self _
      rw [show (∑ v, p.p v * (g * ((X v-x-a)/c))) = g * (∑ v, p.p v * (X v-x-a))/c by
        rw [mul_sum,Finset.sum_div]; apply sum_congr rfl; intros; ring, z]
      ring
variable (K : ℕ → S → Law V) (U : ℕ → S → V → S) (Y : I → S → ℝ) (R : S → ℝ) (z : S)
theorem oneSide (c u : ℝ) (hc : 0 < c) (n : ℕ) (ctl : Control K U Y R c n)
    (init : ∀ i, |Y i z| + u ≤ R z) (i : I) (a : ℝ) (ha : |a| = 1) :
    mean (stopped K U Y R z n) (fun t => potential (excess (a*Y i t) (R t) u c) 0)
       ≤ (12*(n:ℝ))^3:= by
  let F:= fun (m : ℕ) (s : S) => potential (excess (a*Y i s) (R s) u c) m
  have loop (j : ℕ) (hj : j ≤ n) :
      mean (stopped K U Y R z j) (F (n-j)) ≤ (12*(n:ℝ))^3:= by
    induction j with
    | zero =>
      have l : a*Y i z ≤ |Y i z| := (le_abs_self _).trans_eq (by rw [abs_mul,ha,one_mul])
      have h : excess (a*Y i z) (R z) u c = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [init i]) hc.le)
      simp [stopped,run,mean_pure,F,h,potential]
    | succ j ih =>
      have lt : j < n:= hj
      refine le_trans ?_ (ih lt.le)
      rw [stopped,evolve,show n-j = n-(j+1)+1 by omega]
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ ((stopped K U Y R z j).pos s)
      by_cases b : bad Y R s
      · simp only [stop,b,if_true,mean_const]
        unfold F potential
        apply pow_le_pow_left₀ (by positivity)
        simp only [Nat.cast_add,Nat.cast_one]
        linarith
      let f:= change U (Y i) j s
      have id : (fun v => a*Y i (U j s v)-a*Y i s) = fun v => a*f v:= by
        funext v; simp [f,change,mul_sub]
      have av : mean (K j s) (fun v => a*f v) = a*mean (K j s) f:= by
        simp only [mean,mul_sum]; apply sum_congr rfl; intros; ring
      simp only [stop,b,if_false]
      apply avgStep (K j s) (fun v => a*Y i (U j s v)) (fun v => R (U j s v))
        (a*Y i s) (R s) u c _ hc
      · intro v hv
        rw [id,av]
        refine (le_abs_self _).trans ?_
        rw [abs_mul,ha,one_mul]
        exact ctl.drift j lt s b i v hv
      intro v hv
      rw [id,av,← mul_sub,← mul_sub,abs_mul,ha,one_mul]
      exact ctl.noise j lt s b i v hv
  simpa only [Nat.sub_self] using loop n le_rfl
end Cap08
end
noncomputable section
namespace Cap08
open SWlk SStop Cap05 Finset
open scoped Classical
variable {S V I : Type} [Fintype S] [Fintype V] [Fintype I]
theorem commonStop (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (z : S)
    (c u : ℝ) (hc : 0 < c) (hu : 0 < u) (n : ℕ) (ctl : Control K U Y R c n)
    (init : ∀ i, |Y i z| + u ≤ R z) :
    (∑ j ∈ range n, incoming K U Y R z j)*(u/c)^6 ≤
      Fintype.card I * (2*(12*(n:ℝ))^3):= by
  have safe : ¬bad Y R z:= fun ⟨i,h⟩ => by linarith [init i]
  let p:= stopped K U Y R z n
  let F:= fun (i : I) (a : ℝ) (s : S) => potential (excess (a*Y i s) (R s) u c) 0
  have pos (i : I) (a : ℝ) (s : S) : 0 ≤ F i a s:= by unfold F potential; positivity
  have mem (i : I) (a : ℝ) (s : S) (hit : R s ≤ a*Y i s) : (u/c)^6 ≤ F i a s:= by
    have b : u/c ≤ excess (a*Y i s) (R s) u c :=
      le_trans (div_le_div_of_nonneg_right (by linarith) hc.le) (le_max_right _ _)
    refine le_trans (pow_le_pow_left₀ (by positivity) b 6) ?_
    unfold F potential
    simp only [Nat.cast_zero,mul_zero,add_zero,← pow_mul]
    exact le_rfl
  have eq:= first_exit K U Y R z n
  rw [if_neg safe,zero_add] at eq
  rw [← eq,SEdg.mass,sum_mul]
  calc
    _ ≤ ∑ s, ∑ i, (p.p s * F i 1 s + p.p s * F i (-1) s):= by
      apply sum_le_sum
      intro s _
      have pp (i : I) (a : ℝ):= mul_nonneg (p.pos s) (pos i a s)
      split
      · rename_i h
        obtain ⟨i,hi⟩ := h
        refine le_trans ?_ (single_le_sum (f:= fun k => p.p s*F k 1 s+p.p s*F k (-1) s)
          (fun k _ => add_nonneg (pp k _) (pp k _)) (mem_univ i))
        rcases le_abs.mp hi with l|l
        · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (mem i 1 s (by simpa using l)) (p.pos s))
            (pp i _)
        exact le_add_of_nonneg_of_le (pp i _)
          (mul_le_mul_of_nonneg_left (mem i (-1) s (by simpa using l)) (p.pos s))
      rw [zero_mul]
      exact sum_nonneg fun i _ => add_nonneg (pp i _) (pp i _)
    _ ≤ _:= by
      rw [sum_comm,← card_univ,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i _
      rw [sum_add_distrib,two_mul]
      exact add_le_add (oneSide K U Y R z c u hc n ctl init i 1 (by simp))
        (oneSide K U Y R z c u hc n ctl init i (-1) (by simp))
def draw (p : Law S) : Cap07.Draw S:= ⟨p.p,p.pos,p.total⟩
theorem keepLaw (p : Law S) (F : S → Prop) (a : ℝ) (ha : a < 1)
    (hm : SEdg.mass p.p F ≤ a) :
    ∃ q : Cap07.Draw S, (∀ s, 0 < q.w s → 0 < p.p s ∧ ¬F s) ∧
      ∀ (f : S → ℝ) (r δ d : ℝ), 0 ≤ d → |r| ≤ d → |mean p f - r| ≤ δ →
      (∀ s, |f s| ≤ d) → |q.mean f - r| ≤ (δ+2*d*a)/(1-a):= by
  let U:= univ.filter fun s => ¬F s
  have badmass : ∑ s ∈ univ \ U, (draw p).w s ≤ a:= by
    rw [show univ \ U = univ.filter F by ext; simp [U],sum_filter]
    exact hm
  have tot:= sum_sdiff (f:= p.p) (subset_univ U)
  rw [p.total] at tot
  change ∑ s ∈ univ \ U, p.p s ≤ a at badmass
  have hp : 0 < ∑ s ∈ U, p.p s:= by linarith
  let q : Cap07.Draw S:= {
    w:= fun s => if s ∈ U then p.p s/(∑ t ∈ U, p.p t) else 0
    nn:= fun s => by split; exact div_nonneg (p.pos _) hp.le; exact le_rfl
    total:= by rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div,div_self hp.ne'] }
  refine ⟨q,?_,?_⟩
  · intro s h
    simp only [q] at h
    split at h
    · rename_i g
      exact ⟨(by simpa using (lt_div_iff₀ hp).mp h),
        (mem_filter.mp g).2⟩
    exact False.elim (lt_irrefl _ h)
  intro f r δ d hd hr bias cap
  have eq : q.mean f = (∑ s ∈ U, p.p s*f s)/(∑ s ∈ U, p.p s):= by
    simp only [Cap07.Draw.mean,q,ite_mul,zero_mul,div_mul_eq_mul_div,← sum_filter,
      filter_mem_eq_inter,univ_inter,← sum_div]
  rw [eq]
  exact (draw p).clip U f ha hd hr badmass bias cap
theorem selected (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (z : S) (c u a : ℝ)
    (hc : 0 < c) (hu : 0 < u) (ha : a < 1) (n : ℕ)
    (ctl : Control K U Y R c n) (init : ∀ i, |Y i z| + u ≤ R z)
    (big : Fintype.card I * (2*(12*(n:ℝ))^3) ≤ a*(u/c)^6) :
    let p:= stopped K U Y R z n
    SEdg.mass p.p (bad Y R) ≤ a ∧
    ∃ q : Cap07.Draw S, (∀ s, 0 < q.w s → 0 < p.p s ∧ ¬bad Y R s) ∧
      ∀ (f : S → ℝ) (r δ d : ℝ), 0 ≤ d → |r| ≤ d → |mean p f - r| ≤ δ →
      (∀ s, |f s| ≤ d) → |q.mean f - r| ≤ (δ+2*d*a)/(1-a):= by
  intro p
  suffices h : SEdg.mass p.p (bad Y R) ≤ a from ⟨h, keepLaw p _ a ha h⟩
  have safe : ¬bad Y R z:= fun ⟨i,h⟩ => by linarith [init i]
  rw [first_exit,if_neg safe,zero_add]
  exact le_of_mul_le_mul_right ((commonStop K U Y R z c u hc hu n ctl init).trans big)
    (by positivity)
end Cap08
end
noncomputable section
namespace Cap08
open StarLocal SWlk SStop SRun SHst Finset
open scoped Classical
variable {S H I : Type} [Fintype S] (W : S → Finset H)
  (M : ℕ → (s : S) → Option (Move W s)) (Y : I → S → ℝ) (R : S → ℝ)
def Fits {s : S} (a : Move W s) (i : I) (c : ℝ) : Prop :=
  ∃ (A : Finset ℕ) (T : Finset H) (r : ℝ), A ⊆ range a.L ∧ 0 ≤ r ∧
    A.card + r*a.noise ≤ c ∧
    ∀ t, 0 < a.q.p t →
      (part (W s) T).card*a.w.bill a.o a.B + r*a.toll ≤ R (a.next t)-R s ∧
      Y i (a.next t)-Y i s = countMark a A (part (W s) T) t -
        A.card * frac (W s) T + r*(frac (W (a.next t)) T - frac (W s) T)
theorem controlMarks (c : ℝ) (n : ℕ) (hc : 0 ≤ c)
    (fit : ∀ j < n, ∀ s, ¬bad Y R s → ∀ a, M j s = some a → ∀ i, Fits W Y R a i c) :
    Control (process W M) go Y R c n:= by
  have both (j) (hj : j < n) (s) (hs : ¬bad Y R s) (i : I) (t : S)
      (ht : 0 < (process W M j s).p t) :
      |mean (process W M j s) (change go (Y i) j s)| ≤ R t - R s ∧
      |change go (Y i) j s t - mean (process W M j s) (change go (Y i) j s)| ≤ c:= by
    cases h : M j s with
    | none =>
      have e : s = t:= by
        by_contra ne
        simp [process,h,pureLaw,ne] at ht
      subst t
      simp [process,h,mean_pure,change,go,hc]
    | some a =>
      simp only [process,h] at ht ⊢
      obtain ⟨A,T,r,sub,pos,noise,eq⟩ := fit j hj s hs a h i
      have est:= compensated a A sub T r pos (Y i) (fun w hw => (eq w hw).2)
      obtain ⟨x,hx,rfl⟩ := preimage a.q a.next t ht
      exact ⟨est.1.trans (eq x hx).1,(est.2 _ ht).trans noise⟩
  exact ⟨fun j hj s hs i t ht => (both j hj s hs i t ht).1,
    fun j hj s hs i t ht => (both j hj s hs i t ht).2⟩
theorem blockLaw [Fintype I] (z : S) (c u a : ℝ) (hc : 0 < c) (hu : 0 < u)
    (ha : a < 1) (n : ℕ)
    (fit : ∀ j < n, ∀ s, ¬bad Y R s → ∀ b, M j s = some b → ∀ i, Fits W Y R b i c)
    (init : ∀ i, |Y i z| + u ≤ R z)
    (big : Fintype.card I * (2*(12*(n:ℝ))^3) ≤ a*(u/c)^6) :
    let p:= dist (process W M) Y R z n
    SEdg.mass p.p (bad Y R) ≤ a ∧
    ∃ q : Cap07.Draw S, (∀ s, 0 < q.w s → 0 < p.p s ∧ ¬bad Y R s) ∧
      ∀ (f : S → ℝ) (r δ d : ℝ), 0 ≤ d → |r| ≤ d → |mean p f - r| ≤ δ →
      (∀ s, |f s| ≤ d) → |q.mean f - r| ≤ (δ+2*d*a)/(1-a) :=
  selected _ _ _ _ z c u a hc hu ha n (controlMarks W M Y R c n hc.le fit) init big
end Cap08
end
noncomputable section
namespace Cap08
open SWlk Cap04 Cap07 Cap07.Draw Finset
open scoped Classical
variable {n d : ℕ} {Ω : Type} [Fintype Ω]
abbrev Index (n : ℕ):= (Fin n × Fin n) ⊕ (Bool × Fin n)
abbrev Marks (n : ℕ):= Bool → Fin n → ℝ
def errorVec (F : Finset (E n)) (D : ℝ) (A : Marks n) : Index n → ℝ
| .inl (i,j) => common F i j - (if i = j then D else D^2)*n
| .inr (b,i) => A b i
def payment (F : Finset (E n)) (B : Ω → Finset (E n)) (i j : Fin n) :=
  if i = j then Cap07.Draw.hits B i univ else dropPair F B i j
def obs (F : Finset (E n)) (B : Ω → Finset (E n)) (L : Ω → Marks n) :
    Index n → Ω → ℝ
| .inl (i,j) => fun x => -payment F B i j x
| .inr (b,i) => fun x => L x b i
structure Data (p : Law Ω) (F : Finset (E n)) (B : Ω → Finset (E n))
    (L : Ω → Marks n) (r : Bool → ℝ) (d : ℕ) (θ δ c a : ℝ) (fail : Ω → Prop) : Prop where
  sub : ∀ x, B x ⊆ F
  degree : ∀ x i, inc (B x) i ≤ d
  edgeProb : ∀ i j, s(i,j) ∈ F → |(draw p).mean (edge B i j)-θ| ≤ δ
  joint : ∀ i j, i ≠ j → (draw p).mean (fun x => common (B x) i j) ≤ c
  mark : ∀ b i, |mean p (fun x => L x b i) - r b| ≤ c
  unit : ∀ x b i, L x b i ∈ Set.Icc (0:ℝ) 1
  ref : ∀ b, |r b| ≤ 1
  refD : ∀ i j, |(if i = j then θ else 2*θ)*common F i j| ≤ 2*d
  mass : SEdg.mass p.p fail ≤ a
  budget : a < 1
  prob : θ ∈ Set.Icc (0:ℝ) (1/2)
  ds : 0 ≤ δ
  cs : 0 ≤ c
  dt : 1 ≤ (d:ℝ)
variable {p : Law Ω} {F : Finset (E n)} {B : Ω → Finset (E n)}
  {L : Ω → Marks n} {r : Bool → ℝ} {θ δ c a : ℝ} {fail : Ω → Prop}
theorem Data.pay (h : Data p F B L r d θ δ c a fail) (i j : Fin n) :
    |mean p (payment F B i j) - (if i = j then θ else 2*θ)*common F i j| ≤ 2*n*δ+c ∧
    ∀ x, payment F B i j x ∈ Set.Icc (0:ℝ) (2*d) ∧
      common (F \ B x) i j = common F i j - payment F B i j x:= by
  by_cases e : i = j
  · subst j
    simp only [payment,if_true,common,inter_self]
    constructor
    · have q:= (draw p).star F B i univ h.ds h.sub (h.edgeProb i)
      rw [inter_univ] at q
      exact q.trans (by nlinarith [h.cs,mul_nonneg (Nat.cast_nonneg (α:= ℝ) n) h.ds])
    intro x
    have b : near (F \ B x) i = near F i \ near (B x) i:= by ext; simp
    have t : near (B x) i ⊆ near F i:= fun _ ht => near_iff.mpr (h.sub x (near_iff.mp ht))
    simp only [Cap07.Draw.hits,inter_univ,b]
    refine ⟨⟨by positivity,?_⟩,?_⟩
    · rw [near_card]; exact_mod_cast (h.degree x i).trans (by omega : d ≤ 2*d)
    rw [card_sdiff_of_subset t,Nat.cast_sub (card_le_card t)]
  simp only [payment,if_neg e]
  exact ⟨(draw p).actualMean F B i j h.ds h.sub h.edgeProb (h.joint i j e),
    fun x => dropRange F B i j x (h.sub x) (h.degree x)⟩
def toll (n d : ℕ) (D θ δ c a : ℝ) :=
  (2*n*δ+c+2*(2*d:ℝ)*a)/(1-a) + θ^2*D^2*n
theorem Data.move (h : Data p F B L r d θ δ c a fail) (D : ℝ) (A : Marks n) :
    ∃ μ : Draw Ω, (∀ x, 0 < μ.w x → 0 < p.p x ∧ ¬fail x) ∧
    (∀ k x y, obs F B L k x - obs F B L k y ≤ 2*(d:ℝ)) ∧
    ∀ x k, ∃ q ∈ Set.Icc (0:ℝ) 1,
      |errorVec (F \ B x) (D*(1-θ)) (fun b i => A b i + L x b i - r b) k -
       q*errorVec F D A k - (obs F B L k x - μ.mean (obs F B L k))| ≤
        toll n d D θ δ c a:= by
  obtain ⟨μ,supp,clip⟩ := keepLaw p fail a h.budget h.mass
  have hd:= h.dt
  have hp:= h.prob
  have ht:= hp.1
  have hz : θ ≤ 1/2:= hp.2
  refine ⟨μ,supp,?_,?_⟩
  · rintro (⟨i,j⟩|⟨b,i⟩) x y
    · simp only [obs]
      linarith [((h.pay i j).2 x).1.1, ((h.pay i j).2 y).1.2]
    simp only [obs]
    linarith [(h.unit x b i).2,(h.unit y b i).1]
  rintro x (⟨i,j⟩|⟨b,i⟩)
  · have pay:= h.pay i j
    have est:= clip _ _ _ _ (by positivity) (h.refD i j) pay.1
      (fun y => by rw [abs_of_nonneg (pay.2 y).1.1]; exact (pay.2 y).1.2)
    have neg : μ.mean (fun y => -payment F B i j y) = -μ.mean (payment F B i j):= by
      simp only [Draw.mean,mul_neg,sum_neg_distrib]
    have pos : 0 ≤ θ^2*D^2*n:= by positivity
    refine ⟨if i = j then 1-θ else 1-2*θ, by split <;> constructor <;> linarith,?_⟩
    simp only [obs,errorVec,neg,(pay.2 x).2,toll]
    rw [abs_le] at est ⊢
    by_cases eq : i = j <;> simp only [eq,if_true,if_false] at est ⊢ <;>
      constructor <;> linarith only [est.1,est.2,pos]
  refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
  have bias : |mean p (fun x => L x b i)-r b| ≤ 2*n*δ+c :=
    (h.mark b i).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) h.ds))
  have est:= clip _ _ _ (2*d) (by positivity) ((h.ref b).trans (by linarith)) bias
    (fun y => by rw [abs_of_nonneg (h.unit y b i).1]; linarith [(h.unit y b i).2])
  simp only [obs,errorVec,one_mul,toll]
  have t : 0 ≤ θ^2*D^2*n:= by positivity
  rw [abs_le] at est ⊢
  constructor <;> linarith only [est.1,est.2,t]
end Cap08
end
noncomputable section
namespace Cap08
open SWlk Cap04 Cap07 Finset
open scoped Classical
variable {n : ℕ} {S Ω : Type} [Fintype Ω]
theorem simultaneous (N d : ℕ) (ok : ℕ → S → Prop)
    (F : S → Finset (E n)) (A : S → Marks n) (D R : ℕ → ℝ)
    (z : S) (u : ℝ) (start : ok 0 z) (hu : 0 ≤ u) (hd : 0 < d)
    (big : ((n:ℝ)^2+2*n)*(12*N)^3 < u^6)
    (init : ∀ k, |errorVec (F z) (D 0) (A z) k| ≤ R 0)
    (floorR : ∀ j ≤ N, 2*(d:ℝ)*u ≤ R j)
    (step : ∀ j < N, ∀ s, ok j s →
      (∀ k, |errorVec (F s) (D j) (A s) k| ≤ R j + 2*d*u) →
      ∃ (p : Law Ω) (B : Ω → Finset (E n)) (L : Ω → Marks n) (r : Bool → ℝ)
        (θ δ c a : ℝ) (fail : Ω → Prop) (next : Ω → S),
      Data p (F s) B L r d θ δ c a fail ∧ D (j+1) = D j*(1-θ) ∧
      toll n d (D j) θ δ c a ≤ R (j+1)-R j ∧
      ∀ x, 0 < p.p x → ¬fail x → ok (j+1) (next x) ∧
        F (next x) = F s \ B x ∧ A (next x) = fun b i => A s b i + L x b i - r b) :
    ∃ s, ok N s ∧ ∀ k, |errorVec (F s) (D N) (A s) k| ≤ R N + 2*d*u:= by
  have size : (Fintype.card (Index n) : ℝ) = (n:ℝ)^2+2*n:= by
    simp [Index,pow_two]
  have hbig : (Fintype.card (Index n) : ℝ)*(12*N)^3 < u^6:= size.symm ▸ big
  have out:= trackDraw (Ω:= Ω) N ok (fun j s => errorVec (F s) (D j) (A s))
    (fun _ _ _ => 0) R z u (2*d) start hu (by positivity) hbig
    (fun i => by simpa using init i)
    (fun j hj _ _ _ => by simpa using floorR j hj)
  simp only [add_zero] at out
  apply out
  intro j hj s hs bound
  obtain ⟨p,B,L,r,θ,δ,c,a,fail,next,h,dens,cost,legal⟩ := step j hj s hs bound
  obtain ⟨μ,supp,osc,est⟩ := h.move (D j) (A s)
  refine ⟨μ,next,obs (F s) B L,fun i x y _ _ => osc i x y,?_⟩
  intro x hx
  obtain ⟨hp,hg⟩ := supp x hx
  obtain ⟨good,hf,hm⟩ := legal x hp hg
  refine ⟨good,?_⟩
  intro i
  obtain ⟨q,hq,eq⟩ := est x i
  refine ⟨q,hq,?_⟩
  rw [hf,dens,hm]
  exact eq.trans cost
end Cap08
end
noncomputable section
namespace Cap08
open Finset SimpleGraph Cap03 Cap04 Cap07.Draw
open scoped Classical
variable {n d a : ℕ}
theorem prune (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hn : 1600 ≤ n) (big : scale d ^ 2 ≤ n) (ha : a = n / scale d + 1)
    (sub : I ⊆ Icc ((n+3)/4) (n/2)) (many : n/20 ≤ I.card)
    (trees : ∀ k ∈ I, (T k).maxDegree ≤ d ∧
      n/210 ≤ (univ.filter fun v => (T k).degree v = 1).card)
    (l : ℕ) (lt : l ≤ n/100) :
    ∃ (J : Finset I) (L : Finset ℕ) (A : (k : I) → Finset (Fin k))
      (P : (k : I) → Fin k → Fin k),
      J.card = n/32 ∧ L ⊆ I ∧ L.card = l ∧ (∀ k ∈ J, k.val ∉ L) ∧
      (∀ k ∉ J, A k = ∅) ∧ (∀ k : I, Cut (T k) (A k) (P k)) ∧
      (∀ k ∈ J, (A k).card = 100000*a ∧ 1000*k.val ≤ 485*n) ∧
      ∀ (f : (k : I) → Fin k → Fin n) (k : I), k ∈ J →
        Set.InjOn (f k) (↑(univ \ A k) : Set (Fin k)) →
        (tags (A k) (P k) (f k)).card = 100000*a ∧ 1000*(core (A k) (f k)).card ≤ 485*n:= by
  obtain ⟨K,hK,ks,small⟩ := smallTrees I (by omega) sub many
  have room : l ≤ (I \ K).card:= by rw [card_sdiff_of_subset hK]; omega
  obtain ⟨L,hL,ls⟩ := exists_subset_card_eq room
  let b : K ↪ I:= ⟨fun k => ⟨k.val,hK k.property⟩,fun u v e => Subtype.ext (congrArg (fun t : I => t.val) e)⟩
  let J:= K.attach.map b
  have key (k : I) (hk : k ∈ J) : k.val ∈ K:= by
    obtain ⟨w,_,rfl⟩ := mem_map.mp hk
    exact w.property
  obtain ⟨w,_,_,_,budget,eq⟩ := parameters big
  rw [← ha] at eq
  subst w
  have cuts (k : I) : ∃ (U : Finset (Fin k)) (g : Fin k → Fin k),
      (k ∉ J → U = ∅) ∧ Cut (T k) U g ∧ (k ∈ J → U.card = 100000*a):= by
    by_cases h : k ∈ J
    · obtain ⟨deg,leaves⟩ := trees k k.property
      obtain ⟨U,g,_,cnt,ok⟩ := pendant (T k) deg _ _ (fun x hx => (mem_filter.mp hx).2)
        (budget.trans leaves)
      exact ⟨U,g,by simp [h],ok,fun _ => cnt⟩
    exact ⟨∅,id,fun _ => rfl,⟨Function.injective_id.injOn,by simp⟩,by simp [h]⟩
  choose A P h using cuts
  have sizeJ (k : I) (hk : k ∈ J) : 1000*k.val ≤ 485*n:= by
    have:= small k (key k hk)
    omega
  refine ⟨J,L,A,P,by simp [J,ks],hL.trans sdiff_subset,ls,
    fun k hk hl => (mem_sdiff.mp (hL hl)).2 (key k hk),fun k => (h k).1,
    fun k => (h k).2.1,fun k hk => ⟨(h k).2.2 hk,sizeJ k hk⟩,?_⟩
  intro f k hk inj
  constructor
  · have cu:= (h k).2.1
    rw [tags,card_image_of_injOn, (h k).2.2 hk]
    intro x hx y hy eq
    exact cu.1 hx hy (inj (mem_sdiff.mpr ⟨mem_univ _,(cu.2 x hx).1⟩)
      (mem_sdiff.mpr ⟨mem_univ _,(cu.2 y hy).1⟩) eq)
  have s : (core (A k) (f k)).card ≤ k.val :=
    card_image_le.trans (by simpa using card_le_univ (univ \ A k))
  exact (Nat.mul_le_mul_left 1000 s).trans (sizeJ k hk)
theorem residualDegree (Q : Finset (E n)) (ν α lam : ℝ) (hn : 100 ≤ n)
    (hv : 2000000 ≤ ν*n) (tiny : 10*lam ≤ ν) (sm : 1000*α ≤ ν)
    (sizeQ : 2*(Q.card:ℝ) ≤ (ν+lam)*n^2 + 6250*n)
    (dev : ∀ i, |Cap07.Draw.common Q i i - (Q.card:ℝ)/(n.choose 2:ℝ)*n| ≤ α*n)
    (s : ℕ) (hs : 2*ν*n ≤ s) : ∀ i, (near Q i).card ≤ s:= by
  have nn : (100:ℝ) ≤ n:= by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1:= by linarith
  have eq : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2:= by
    have h : n*(n-1) = 2*(n.choose 2):= by
      have t:= Nat.descFactorial_eq_factorial_mul_choose n 2
      rw [Nat.mul_comm]; simpa [Nat.descFactorial_succ,Nat.factorial] using t
    have h' : (n:ℝ)*((n:ℝ)-1) = 2*(n.choose 2:ℝ):= by
      rw [← Nat.cast_one (R:= ℝ),← Nat.cast_sub (by omega : 1 ≤ n)]
      exact_mod_cast h
    linarith
  have pn : 0 < (n:ℝ):= by linarith
  have upper : (Q.card:ℝ)/(n.choose 2:ℝ)*n ≤ 3/2*ν*n:= by
    rw [eq,show (Q.card:ℝ)/(n*((n:ℝ)-1)/2)*n = 2*Q.card/((n:ℝ)-1) by field_simp]
    rw [div_le_iff₀ hp]
    have a1:= mul_le_mul_of_nonneg_right hv pn.le
    have a2:= mul_le_mul_of_nonneg_right tiny (sq_nonneg (n:ℝ))
    have a3:= mul_le_mul_of_nonneg_right nn (by linarith : 0 ≤ ν*n)
    linarith only [sizeQ,a1,a2,a3,pn]
  intro i
  have h:= (abs_le.mp (dev i)).2
  rw [Cap07.Draw.common,inter_self] at h
  apply Nat.cast_le (α:= ℝ) |>.mp
  linarith only [upper,h,hs,mul_le_mul_of_nonneg_right sm pn.le,hv]
end Cap08
end
noncomputable section
namespace Cap08
open SRun SWlk SStop StarBridge StarPairs SSt StarLocal Finset
open scoped Classical
variable {S I : Type} [Fintype S] (K : ℕ → S → Law S) (Y : I → S → ℝ) (R : S → ℝ) (z : S)
def flux (A : S → Prop) (P : S → ℝ) (j : ℕ) :=
  ∑ s ∈ aliveAt K Y R z A j, (dist K Y R z j).p s * P s
theorem increment (A : S → Prop) (P F : S → ℝ) (j : ℕ)
    (step : ∀ s, 0 < (dist K Y R z j).p s → ¬bad Y R s →
      mean (K j s) (fun t => F t-F s) = if A s then P s else 0) :
    mean (dist K Y R z (j+1)) F - mean (dist K Y R z j) F =
      flux K Y R z A P j:= by
  unfold flux aliveAt
  rw [← restrictSum,dist,stopped,evolve]
  unfold mean
  rw [← sum_sub_distrib,alive,sum_filter]
  apply sum_congr rfl
  intro s _
  unfold stopped
  rw [← mul_sub]
  rcases ((run (pureLaw z) K (stop Y R go) j).pos s).eq_or_lt with h|h
  · simp [← h]
  by_cases b : bad Y R s
  · simp [stop,b,← sum_mul,(K j s).total]
  have d:= step s h b
  simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,(K j s).total,one_mul] at d
  simp only [stop,b,if_false,go,not_false_eq_true,and_true,d]
  by_cases g : A s <;> simp [g]
theorem terminal (A : ℕ → S → Prop) (P : ℕ → S → ℝ) (F : S → ℝ) (n : ℕ)
    (step : ∀ j < n, ∀ s, 0 < (dist K Y R z j).p s → ¬bad Y R s →
      mean (K j s) (fun t => F t-F s) = if A j s then P j s else 0) :
    mean (dist K Y R z n) F - F z = ∑ j ∈ range n, flux K Y R z (A j) (P j) j:= by
  induction n with
  | zero => simp [dist,stopped,run,mean_pure]
  | succ n ih =>
    rw [sum_range_succ,← ih (fun j hj => step j (by omega)),
      ← increment K Y R z _ _ F n (step n (by omega))]
    ring
variable {H : Type} {W : S → Finset H} {s : S}
variable {n L : ℕ} [Fintype H] (s₀ : State n H) (clock : s₀.1.val < n)
  (b : Fin L ↪ Fin n) (q : Law (Tape L (pool s₀)))
end Cap08
end
open SimpleGraph Finset Cap03
open scoped Classical
noncomputable section
namespace Cap09
variable {k n d K m q : ℕ} {G : SimpleGraph (Fin k)} {A B : Finset (Fin k)}
  {P : Fin k → Fin k} {p : ℕ → ℕ}
def retract (h : Cut G A P) (x : Fin k) : ↥(univ \ A : Finset (Fin k)) :=
  if hx : x ∈ A then ⟨P x,mem_sdiff.mpr ⟨mem_univ _,(h.2 x hx).1⟩⟩
  else ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
theorem fixed (h : Cut G A P) (x : ↥(univ \ A : Finset (Fin k))) :
    retract h x.val = x:= by
  simp [retract,(mem_sdiff.mp x.property).2]
theorem project (h : Cut G A P) {x y} (e : G.Adj x y) :
    retract h x = retract h y ∨ G.Adj (retract h x).val (retract h y).val:= by
  by_cases a : x ∈ A
  · have b:= h.2 x a
    rw [(b.2 y).mp e]
    left
    simp [retract,a,b.1]
  by_cases b : y ∈ A
  · have c:= h.2 y b
    rw [(c.2 x).mp e.symm]
    left
    simp [retract,b,c.1]
  right
  simpa [retract,a,b]
theorem prunedTree (t : G.IsTree) (h : Cut G A P) :
    (G.induce (↑(univ \ A) : Set (Fin k))).IsTree:= by
  let H:= G.induce (↑(univ \ A) : Set (Fin k))
  have walk {x y} (w : G.Walk x y) : H.Reachable (retract h x) (retract h y):= by
    induction w with
    | nil => exact .rfl
    | cons e _ ih =>
      rcases project h e with a|a
      · rw [a]; exact ih
      exact (show H.Adj _ _ from a).reachable.trans ih
  refine { preconnected:= ?_, nonempty:= ⟨retract h t.connected.nonempty.some⟩, isAcyclic:= t.isAcyclic.induce _ }
  intro x y
  simpa only [fixed] using walk (t.connected.preconnected x.val y.val).some
theorem linkedCore (t : G.IsTree) (h : Cut G A P) : Linked G (univ \ A):= by
  intro H hH x hx y hy
  let U:= G.induce (↑(univ \ A) : Set (Fin k))
  have walk {a b} (w : U.Walk a b) : H.Reachable a.val b.val:= by
    induction w with
    | nil => exact .rfl
    | @cons i j _ e _ ih => exact (hH _ i.property _ j.property e).reachable.trans ih
  exact walk ((prunedTree t h).connected.preconnected ⟨x,hx⟩ ⟨y,hy⟩).some
structure Listing (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (m : ℕ)
    (f : ℕ → Fin k) (p : ℕ → ℕ) : Prop where
  sub : (range m).image f ⊆ B
  conn : Linked G ((range m).image f)
  inj : Set.InjOn f ↑(range m)
  parent : ∀ j < m, 0 < j → p j < j ∧ ∀ i < j, G.Adj (f i) (f j) ↔ i = p j
theorem listCore (t : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (hm : 0 < m) (le : m ≤ B.card) : ∃ f p, Listing G B m f p:= by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      obtain ⟨x,hx⟩ := ne
      refine ⟨fun _ => x,fun _ => 0,?_,?_,?_,?_⟩
      · simpa using hx
      · simp [Linked]
      · intro i hi j hj _
        simp only [mem_coe,mem_range] at hi hj
        omega
      · intro j hj h; omega
    obtain ⟨f,p,u⟩ := ih (by omega) (by omega)
    let S:= (range m).image f
    have sz : S.card = m:= (card_image_of_injOn u.inj).trans (card_range m)
    obtain ⟨x,hx,y,hy,e⟩ := Cap04.within lk
      (show S.Nonempty from card_pos.mp (by omega)) u.sub (by intro eq; rw [eq] at sz; omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨yb,ys⟩ := mem_sdiff.mp hy
    let g:= Function.update f m y
    have old (i) (hi : i < m) : g i = f i:= Function.update_of_ne hi.ne _ _
    have new : g m = y:= Function.update_self _ _ _
    have eq : (range (m+1)).image g = insert y S:= by
      rw [range_add_one,image_insert,new]
      exact congrArg (insert y) (image_congr fun i hi => old i (mem_range.mp hi))
    refine ⟨g,Function.update p m a,?_,?_,?_,?_⟩
    · rw [eq]; exact insert_subset yb u.sub
    · rw [eq]; exact link_step u.conn (mem_image_of_mem _ ha) e
    · apply injOn_of_card_image_eq
      rw [eq,card_insert_of_notMem ys,sz,card_range]
    intro j hj pos
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [Function.update_self,new]
      refine ⟨mem_range.mp ha,fun i hi => ?_⟩
      rw [old _ hi]
      exact ⟨fun adj => u.inj (mem_range.mpr hi) ha
        (unique_old t u.conn (mem_image_of_mem _ ha) ys e _ (mem_image_of_mem _ (mem_range.mpr hi)) adj),
        fun b => b.symm ▸ e⟩
    rw [Function.update_of_ne lt.ne,old _ lt]
    obtain ⟨b,c⟩ := u.parent j lt pos
    refine ⟨b,fun i hi => ?_⟩
    rw [old _ (hi.trans lt)]
    exact c i hi
theorem Listing.degree {f : ℕ → Fin k} (u : Listing G B m f p) (deg : G.maxDegree ≤ d)
    (i : ℕ) : (SCut.children p (range m) i).card ≤ d:= by
  let C:= SCut.children p (range m) i
  have sub : C.image f ⊆ G.neighborFinset (f i):= by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,c⟩ := mem_filter.mp hj
    exact (G.mem_neighborFinset _ _).mpr (((u.parent j (mem_range.mp a) (by omega)).2 i c).mpr b.symm)
  have h:= card_le_card sub
  rw [card_image_of_injOn (u.inj.mono (show (↑C : Set ℕ) ⊆ ↑(range m) from
    fun _ hj => (mem_filter.mp hj).1)),card_neighborFinset_eq_degree] at h
  exact h.trans ((G.degree_le_maxDegree _).trans deg)
theorem schedule (t : G.IsTree) (h : Cut G A P) (deg : G.maxDegree ≤ d) (K : ℕ) :
    let U:= univ \ A
    ∃ f p q, Listing G U U.card f p ∧ (range U.card).image f = U ∧
      SCut.Schedule p d K (range U.card) q ∧ q*K < U.card:= by
  intro U
  obtain ⟨x,hx⟩ := (prunedTree t h).connected.nonempty
  have ne : U.Nonempty:= ⟨x,hx⟩
  have pos:= card_pos.mpr ne
  obtain ⟨f,p,u⟩ := listCore t (linkedCore t h) ne pos le_rfl
  have cl : SCut.Closed p (range U.card):= by
    refine ⟨mem_range.mpr pos,fun i hi ni => ?_⟩
    have a:= mem_range.mp hi
    have b:= (u.parent i a (by omega)).1
    exact ⟨mem_range.mpr (b.trans a),b⟩
  obtain ⟨q,r,s⟩ := SCut.splitTree _ cl d K (u.degree deg)
  rw [card_range] at s
  exact ⟨f,p,q,u,eq_of_subset_of_card_le u.sub
    (by rw [card_image_of_injOn u.inj,card_range]),r,s⟩
def height (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : p i < i then height p (p i) + 1 else 0
termination_by i
structure Piece (p : ℕ → ℕ) (D V : Finset ℕ) (r : ℕ) : Prop where
  root : r ∈ V
  dis : Disjoint D V
  ext : r ≠ 0 → p r ∈ D ∧ p r < r
  inner : ∀ i ∈ V, i ≠ r → p i ∈ V ∧ p i < i
variable {D V S : Finset ℕ} {r : ℕ}
def idx (V : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < V.card then (V.orderIsoOfFin rfl ⟨i,h⟩).val else 0
def rankIn (V : Finset ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ V then ((V.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0
theorem idx_mem (i : ℕ) (hi : i < V.card) : idx V i ∈ V:= by
  rw [idx,dif_pos hi]
  exact Subtype.property _
theorem rank_mem {x : ℕ} (hx : x ∈ V) : rankIn V x < V.card:= by
  rw [rankIn,dif_pos hx]
  exact Fin.isLt _
theorem undo {x : ℕ} (hx : x ∈ V) : idx V (rankIn V x) = x:= by
  rw [idx,dif_pos (rank_mem hx)]
  simp [rankIn,hx]
theorem sorted {i j : ℕ} (hi : i < V.card) (hj : j < V.card) :
    idx V i < idx V j ↔ i < j:= by
  rw [idx,dif_pos hi,idx,dif_pos hj]
  exact (V.orderIsoOfFin rfl).lt_iff_lt
theorem Piece.first (b : Piece p D V r) : idx V 0 = r:= by
  have a:= card_pos.mpr (show V.Nonempty from ⟨r,b.root⟩)
  by_contra ne
  obtain ⟨c,e⟩ := b.inner _ (idx_mem 0 a) ne
  have z:= (sorted (rank_mem c) a).mp (by rw [undo c]; exact e)
  omega
def localPar (p : ℕ → ℕ) (V : Finset ℕ) (i : ℕ):= rankIn V (p (idx V i))
theorem Piece.parent (b : Piece p D V r) (i : ℕ) (pos : 0 < i) (hi : i < V.card) :
    localPar p V i < i ∧ idx V (localPar p V i) = p (idx V i):= by
  have ne:= (sorted (pos.trans hi) hi).mpr pos
  rw [b.first] at ne
  obtain ⟨a,c⟩ := b.inner _ (idx_mem _ hi) ne.ne'
  exact ⟨(sorted (rank_mem a) hi).mp (by rw [undo a]; exact c),undo a⟩
def Piece.order (b : Piece p D V r) : StarLocal.Window.Order V.card where
  par:= localPar p V
  depth:= height (localPar p V)
  zero:= by rw [height]; simp
  prior:= fun i a c => (b.parent i a c).1
  inc:= fun i a c => by rw [height,dif_pos (b.parent i a c).1]
theorem idx_inj (V : Finset ℕ) : Set.InjOn (idx V) ↑(range V.card):= by
  intro i hi j hj e
  have a:= mem_range.mp hi
  have c:= mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun h => ((sorted c a).mpr h).ne e.symm)
    (le_of_not_gt fun h => ((sorted a c).mpr h).ne e)
structure Calendar (p : ℕ → ℕ) (d K : ℕ) (S : Finset ℕ) (m : ℕ) where
  past : ℕ → Finset ℕ
  block : ℕ → Finset ℕ
  root : ℕ → ℕ
  start : past 0 = ∅
  finish : past m = S
  advance : ∀ j < m, past (j+1) = past j ∪ block j
  valid : ∀ j < m, Piece p (past j) (block j) (root j)
  first : ∀ j < m, root j = 0 ↔ j = 0
  low : ∀ j < m, 0 < j → K ≤ (block j).card
  high : ∀ j < m, (block j).card ≤ 1+d*K
theorem calendar (h : SCut.Schedule p d K S q) :
    Nonempty (Calendar p d K S (q+1)):= by
  induction h with
  | @start S cl hi =>
    refine ⟨⟨fun j => if j = 0 then ∅ else S,fun _ => S,fun _ => 0,
      rfl,rfl,?_,?_,?_,?_,fun _ _ => hi⟩⟩
    · intro j hj; obtain rfl : j = 0:= by omega
      simp
    · intro j hj; obtain rfl : j = 0:= by omega
      exact ⟨cl.1,disjoint_empty_left _,fun e => (e rfl).elim,cl.2⟩
    · intro j hj; omega
    · intro j hj pos; omega
  | @push S V q x prev dis lo hi r out lt inner ih =>
    obtain ⟨a⟩ := ih
    let D:= fun j => if j ≤ q+1 then a.past j else S ∪ V
    let W:= fun j => if j < q+1 then a.block j else V
    let y:= fun j => if j < q+1 then a.root j else x
    refine ⟨⟨D,W,y,by simp [D,a.start],by simp [D],?_,?_,?_,?_,?_⟩⟩
    · intro j hj
      by_cases h : j < q+1
      · simp only [D,W,if_pos h,if_pos (show j ≤ q+1 by omega),
          if_pos (show j+1 ≤ q+1 by omega),a.advance j h]
      obtain rfl : j = q+1:= by omega
      simp [D,W,a.finish]
    · intro j hj
      by_cases h : j < q+1
      · simpa only [D,W,y,if_pos h,if_pos h.le] using a.valid j h
      obtain rfl : j = q+1:= by omega
      simp only [D,W,y,le_refl,if_true,lt_self_iff_false,if_false,a.finish]
      exact ⟨r,dis,fun _ => ⟨out,lt⟩,inner⟩
    · intro j hj
      unfold y
      split
      · exact a.first j (by omega)
      omega
    · intro j hj pos
      unfold W
      split
      · exact a.low j (by omega) pos
      exact lo
    · intro j hj
      unfold W
      split
      · exact a.high j (by omega)
      exact hi
namespace Calendar
variable (a : Calendar p d K S m)
theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ m) : a.past i ⊆ a.past j:= by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [a.advance j (by omega)]
    exact (ih (by omega)).trans subset_union_left
theorem bound {i : ℕ} (hi : i ≤ m) : a.past i ⊆ S :=
  (a.mono hi le_rfl).trans (le_of_eq a.finish)
theorem enters {j : ℕ} (hj : j < m) : a.block j ⊆ a.past (j+1):= by
  rw [a.advance j hj]
  exact subset_union_right
theorem once {i j x : ℕ} (hi : i < m) (hj : j < m)
    (xi : x ∈ a.block i) (xj : x ∈ a.block j) : i = j:= by
  rcases lt_trichotomy i j with l|l|l
  · exact (disjoint_left.mp (a.valid j hj).dis (a.mono l hj.le (a.enters hi xi)) xj).elim
  · exact l
  exact (disjoint_left.mp (a.valid i hi).dis (a.mono l hi.le (a.enters hj xj)) xi).elim
theorem moment (x : ℕ) (hx : x ∈ S) : ∃! j, j < m ∧ x ∈ a.block j:= by
  have ex (i) (hi : i ≤ m) (h : x ∈ a.past i) : ∃ j < i, x ∈ a.block j:= by
    induction i with
    | zero => simp [a.start] at h
    | succ i ih =>
      rw [a.advance i hi] at h
      rcases mem_union.mp h with b|b
      · obtain ⟨j,hj,e⟩ := ih (by omega) b
        exact ⟨j,by omega,e⟩
      exact ⟨i,by omega,b⟩
  obtain ⟨j,hj,e⟩ := ex m le_rfl (by rw [a.finish]; exact hx)
  exact ⟨j,⟨hj,e⟩,fun _ h => a.once h.1 hj h.2 e⟩
theorem volume (i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range i, (a.block j).card = (a.past i).card:= by
  induction i with
  | zero => simp [a.start]
  | succ i ih =>
    rw [sum_range_succ,ih (by omega),a.advance i hi,card_union_of_disjoint (a.valid i hi).dis]
theorem squares : ∑ j ∈ range m, (a.block j).card ^ 2 ≤ (1+d*K)*S.card:= by
  calc
    _ ≤ ∑ j ∈ range m, (1+d*K)*(a.block j).card:= by
      apply sum_le_sum
      intro j hj
      rw [sq]
      exact Nat.mul_le_mul_right _ (a.high _ (mem_range.mp hj))
    _ = _:= by rw [← mul_sum,a.volume m le_rfl,a.finish]
include a in
theorem steps : m ≤ S.card:= by
  have z:= a.volume m le_rfl
  rw [a.finish] at z
  rw [← z]
  simpa using sum_le_sum (s:= range m) (f:= fun _ => 1)
    (g:= fun j => (a.block j).card) fun j hj =>
      card_pos.mpr (show (a.block j).Nonempty from ⟨_,(a.valid j (mem_range.mp hj)).root⟩)
theorem closed {j : ℕ} (hj : j ≤ m) (x) (hx : x ∈ a.past j) (ne : x ≠ 0) :
    p x ∈ a.past j:= by
  induction j with
  | zero => simp [a.start] at hx
  | succ j ih =>
    rw [a.advance j hj] at hx ⊢
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (ih (by omega) h)
    by_cases e : x = a.root j
    · subst x
      exact mem_union_left _ ((a.valid j hj).ext ne).1
    exact mem_union_right _ ((a.valid j hj).inner x h e).1
end Calendar
open SSt StarLocal SRun SHst SWlk SStop
abbrev Ω (n : ℕ):= SSt.State n (Fin n)
variable {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)} {s : Ω n}
def labels (le : k ≤ n) (f : ℕ → Fin k) (i : ℕ):= Fin.castLE le (f i)
theorem Listing.labelsInj {f : ℕ → Fin k} (u : Listing G B m f p) (le : k ≤ n) :
    Set.InjOn (labels le f) ↑(range m):= by
  intro i hi j hj e
  exact u.inj hi hj (Fin.ext (congrArg (fun x : Fin n => x.val) e))
def tile (g : ℕ → Fin n) (V : Finset ℕ) (hg : Set.InjOn g ↑V) : Fin V.card ↪ Fin n where
  toFun i:= g (idx V i.val)
  inj' := fun i j e => Fin.ext ((idx_inj V) (mem_range.mpr i.isLt)
    (mem_range.mpr j.isLt) (hg (idx_mem _ i.isLt) (idx_mem _ j.isLt) e))
theorem tileImage (hg : Set.InjOn g ↑V) : univ.image (tile g V hg) = V.image g:= by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,idx_mem _ i.isLt,rfl⟩
  intro h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨⟨_,rank_mem hy⟩,mem_univ _,congrArg g (undo hy)⟩
def outside (g : ℕ → Fin n) (p : ℕ → ℕ) (r : ℕ) : Option (Fin n) :=
  if r = 0 then none else some (g (p r))
structure Valid (p : ℕ → ℕ) (g : ℕ → Fin n) (J : Fin n → Finset (Fin n))
    (D : Finset ℕ) (s : Ω n) : Prop where
  inj : Set.InjOn s.2.2 ↑(D.image g)
  free : pool s = univ \ (D.image g).image s.2.2
  link : ∀ i ∈ D, i ≠ 0 → s.2.2 (g i) ∈ J (s.2.2 (g (p i)))
def initial (n : ℕ) : Ω n:= (0,univ,id)
theorem emptyValid : Valid p g J ∅ (initial n):= by
  constructor <;> simp [SSt.pool,initial]
theorem Valid.room (u : Valid p g J D s) (hg : Set.InjOn g ↑D) :
    (pool s).card = n - D.card:= by
  rw [u.free,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_image_of_injOn u.inj,card_image_of_injOn hg]
theorem pool_exact {L : ℕ} (b : Fin L ↪ Fin n) (a : Tape L (pool s))
    {F : Finset (Fin n)} (eq : pool s = univ \ F.image s.2.2)
    (dis : Disjoint F (univ.image b)) :
    SHst.erase (pool s) a = univ \ (F ∪ univ.image b).image (place s b a):= by
  have old : F.image (place s b a) = F.image s.2.2 :=
    image_congr fun i hi => oldLabel s b a _ (disjoint_left.mp dis hi)
  have new : (univ.image b).image (place s b a) =
      (StarLocal.used a).image (fun x => x.val):= by
    ext x
    simp only [StarLocal.used,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨a i,⟨i,rfl⟩,(newLabel s b a i).symm⟩
    rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨b i,⟨i,rfl⟩,newLabel s b a i⟩
  rw [SHst.erase_eq,image_union,old,new]
  ext x
  simp only [mem_sdiff,mem_union,mem_univ,true_and]
  have e : x ∈ pool s ↔ x ∉ F.image s.2.2:= by rw [eq]; simp
  rw [e,not_or]
  simp only [mem_image,StarLocal.used]
theorem advanceValid (b : Piece p D V r) (hg : Set.InjOn g ↑(D ∪ V))
    (hV : Set.InjOn g ↑V) (u : Valid p g J D s)
    (cl : ∀ i ∈ D, i ≠ 0 → p i ∈ D) (t : s.1.val < n)
    (w : Window (pool s)) (host : w.N = nearGraph (pool s) J)
    (v : pool s) (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (small : SEdg.pairs V.card*w.r < 1) (spare : (V.card : ℝ) < size (pool s))
    (z : Ω n)
    (hz : 0 < (make s t (tile g V hV) b.order J w (outside g p r) v ok small spare).step.p z) :
    z.1.val = s.1.val + 1 ∧ Valid p g J (D ∪ V) z ∧
      ∀ i ∈ D, z.2.2 (g i) = s.2.2 (g i):= by
  let l:= tile g V hV
  let a:= make s t l b.order J w (outside g p r) v ok small spare
  obtain ⟨y,hy,rfl⟩ := preimage a.q a.next z hz
  obtain ⟨inj,edge,ext⟩ := realizes s l y t b.order J w host (outside g p r) v ok small spare hy
  have dis : Disjoint (D.image g) (univ.image l):= by
    rw [show univ.image l = V.image g from tileImage hV]
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have eq:= hg (mem_union_right D hj) (mem_union_left V hi) e
    exact disjoint_left.mp b.dis hi (eq ▸ hj)
  have prev (i) (hi : i ∈ D) : place s l y (g i) = s.2.2 (g i) :=
    oldLabel s l y _ (disjoint_left.mp dis (mem_image_of_mem _ hi))
  have eq : (D ∪ V).image g = D.image g ∪ univ.image l:= by
    rw [image_union,tileImage]
  refine ⟨rfl,⟨?_,?_,?_⟩,prev⟩
  · rw [eq]
    exact (preserve s l y _ u.inj (fun i hi h => (mem_sdiff.mp (u.free ▸ h)).2
      (mem_image_of_mem _ hi)) dis inj).1
  · rw [eq]
    exact pool_exact l y u.free dis
  intro i hi nz
  change place s l y (g i) ∈ J (place s l y (g (p i)))
  rcases mem_union.mp hi with h|h
  · rw [prev i h,prev _ (cl _ h nz)]
    exact u.link i h nz
  by_cases er : i = r
  · subst i
    have he:= ext (g (p r)) (by simp [outside,nz]) (card_pos.mpr ⟨r,b.root⟩)
    change place s l y (g (idx V 0)) ∈ J (s.2.2 (g (p r))) at he
    rw [b.first] at he
    rw [prev _ (b.ext nz).1]
    exact he
  have pos : 0 < rankIn V i:= by
    by_contra! e
    have h' := undo h
    rw [Nat.eq_zero_of_le_zero e,b.first] at h'
    exact er h'.symm
  have he:= edge ⟨_,rank_mem h⟩ pos
  change place s l y (g (idx V (rankIn V i))) ∈
    J (place s l y (g (idx V (localPar p V (rankIn V i))))) at he
  rw [(b.parent _ pos (rank_mem h)).2,undo h] at he
  exact he
structure Geometry (J : Fin n → Finset (Fin n)) (s : Ω n) (L : ℕ) where
  w : Window (pool s)
  host : w.N = nearGraph (pool s) J
  v : pool s
  ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ)
  small : SEdg.pairs L*w.r < 1
  spare : (L : ℝ) < size (pool s)
theorem geometry {L : ℕ} (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (ref : Fin n ⊕ (Fin n × Fin n) → ℝ) (ρ β u B : ℝ) (c : ℕ)
    (pos : 0 < ((pool s).card : ℝ)) (db : 0 < β) (low : β ≤ ρ-(u+B))
    (base : ∀ x, |ref (.inl x) - ρ| ≤ u)
    (code : ∀ x y, (c : ℝ) ≤ (ref (.inr (x,y))-B)*(pool s).card)
    (ok : ∀ i, |SHst.frac (pool s) (test J i) - ref i| ≤ B)
    (small : SEdg.pairs L*(1/(β * size (pool s))) < 1)
    (spare : (L : ℝ) < size (pool s)) :
    ∃ a : Geometry J s L, a.w.D = ρ ∧ a.w.θ = u+B ∧ a.w.β = β ∧ a.w.k = c:= by
  obtain ⟨⟨w,h,d,e,b,k⟩,o⟩ := tests (pool s) J sym ref ρ β u B c pos db low base code ok
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pool s).card by exact_mod_cast pos)
  exact ⟨⟨w,h,⟨x,hx⟩,by rw [b]; exact o,by rw [Window.r,b]; exact small,spare⟩,d,e,b,k⟩
namespace Calendar
variable (a : Calendar p d K S m) (hg : Set.InjOn g ↑S)
  (pick : ∀ (j : ℕ) (s : Ω n), Option (Geometry J s (a.block j).card))
theorem onBlock (hg : Set.InjOn g ↑S) {j : ℕ} (hj : j < m) :
    Set.InjOn g ↑(a.block j) :=
  hg.mono (fun _ hx => a.bound hj (a.enters hj hx))
def insertMove (j : ℕ) (hj : j < m) (s : Ω n) (t : s.1.val < n)
    (u : Geometry J s (a.block j).card) (hg : Set.InjOn g ↑S) : Move pool s :=
  make s t (tile g _ (a.onBlock hg hj)) (a.valid j hj).order J u.w
    (outside g p (a.root j)) u.v u.ok u.small u.spare
def generator (hg : Set.InjOn g ↑S)
    (pick : ∀ (j : ℕ) (s : Ω n), Option (Geometry J s (a.block j).card))
    (j : ℕ) (s : Ω n) : Option (Move pool s) :=
  if h : j < m ∧ s.1.val = j ∧ j < n ∧ Valid p g J (a.past j) s then
    (pick j s).map (fun u => a.insertMove j h.1 s (h.2.1.symm ▸ h.2.2.1) u hg)
  else none
theorem actual {j : ℕ} (hj : j < m) (hn : m ≤ n) (clock : s.1.val = j)
    (valid : Valid p g J (a.past j) s) (u : Geometry J s (a.block j).card)
    (sel : pick j s = some u) :
    a.generator hg pick j s = some (a.insertMove j hj s (by omega) u hg):= by
  rw [generator,dif_pos ⟨hj,clock,by omega,valid⟩,sel]
  rfl
variable {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
def available (pick : ∀ (j : ℕ) (s : Ω n), Option (Geometry J s (a.block j).card))
    (Y : I → Ω n → ℝ) (R : Ω n → ℝ) :=
  ∀ j < m, ∀ s : Ω n, s.1.val = j → Valid p g J (a.past j) s → ¬bad Y R s →
    ∃ u, pick j s = some u
theorem supported (hn : m ≤ n) (ready : a.available (g:= g) pick Y R)
    (j : ℕ) (hj : j ≤ m) (z : Ω n)
    (pos : 0 < (Cap08.dist (process pool (a.generator hg pick)) Y R (initial n) j).p z) :
    z.1.val ≤ j ∧ Valid p g J (a.past z.1.val) z ∧ (¬bad Y R z → z.1.val = j):= by
  let Q:= process pool (a.generator hg pick)
  induction j generalizing z with
  | zero =>
    simp only [Cap08.dist,stopped,run,pureLaw] at pos
    by_cases e : initial n = z
    · subst z
      refine ⟨le_rfl,?_,fun _ => rfl⟩
      rw [show (initial n).1.val = 0 from rfl,a.start]
      exact emptyValid
    simp [e] at pos
  | succ j ih =>
    let q:= Cap08.dist Q Y R (initial n) j
    rw [Cap08.dist,stopped,run] at pos
    simp only [SWlk.advance] at pos
    obtain ⟨x,hx⟩ := positive_term _ pos
    change 0 < q.p x * _ at hx
    have px : 0 < q.p x:= (q.pos x).lt_of_ne fun e => by rw [← e,zero_mul] at hx; exact lt_irrefl _ hx
    obtain ⟨v,hv⟩ := positive_term _ (pos_of_mul_pos_right hx px.le)
    obtain ⟨le,val,clk⟩ := ih (by omega) x px
    by_cases b : bad Y R x
    · by_cases e : x = z
      · subst z
        exact ⟨by omega,val,fun h => (h b).elim⟩
      simp [stop,b,e] at hv
    have clock:= clk b
    rw [clock] at val
    obtain ⟨u,sel⟩ := ready j hj x clock val b
    by_cases e : v = z
    · subst v
      simp only [stop,b,if_false,Cap08.go,if_true,mul_one] at hv
      change 0 < (process pool (a.generator hg pick) j x).p z at hv
      rw [process,a.actual hg pick hj hn clock val u sel] at hv
      have un : a.past j ∪ a.block j ⊆ S:= by rw [← a.advance j hj]; exact a.bound hj
      obtain ⟨c,v',_⟩ := advanceValid (a.valid j hj) (hg.mono (fun _ h => un h))
        (a.onBlock hg hj) val (a.closed (by omega)) (by omega) u.w u.host u.v u.ok
        u.small u.spare z hv
      rw [clock] at c
      exact ⟨c.le,by rw [c,a.advance j hj]; exact v',fun _ => c⟩
    simp [stop,b,Cap08.go,e] at hv
def remaining (a : Calendar p d K S m) (n j : ℕ) : ℝ:= (n : ℝ) - (a.past j).card
theorem probabilistic (hn : S.card < n) (ready : a.available (g:= g) pick Y R)
    (start : ¬bad Y R (initial n)) (e : ℕ → ℝ) (ep : ∀ j < m, 0 ≤ e j)
    (budget : ∀ j < m, ∀ s : Ω n, ¬bad Y R s → ∀ u : Move pool s,
      a.generator hg pick j s = some u →
        u.w.bill u.o u.B ≤ e j ∧ Cap08.jointCost pool u ≤ e j) :
    Cap08.Schedule pool (a.generator hg pick) Y R (initial n) m (a.remaining n) e:= by
  have steps:= a.steps.trans hn.le
  refine ⟨start,?_,?_,ep,?_⟩
  · intro j hj
    exact sub_pos.mpr (by exact_mod_cast (card_le_card (a.bound hj)).trans_lt hn)
  · intro j hj
    exact sub_le_sub_left (Nat.cast_le.mpr (card_le_card (a.mono (Nat.le_succ _) hj))) _
  intro j hj x good pos
  obtain ⟨_,v,c⟩ := a.supported hg pick Y R steps ready j hj.le x pos
  have clock:= c good
  rw [clock] at v
  obtain ⟨u,sel⟩ := ready j hj x clock v good
  have act:= a.actual hg pick hj steps clock v u sel
  have sz : size (pool x) = a.remaining n j:= by
    rw [remaining,size,Fintype.card_coe,v.room (hg.mono (fun _ h => a.bound hj.le h)),
      Nat.cast_sub ((card_le_card (a.bound hj.le)).trans hn.le)]
  refine ⟨_,act,sz,?_,budget j hj x good _ act⟩
  change size (pool x) - ((a.block j).card : ℝ) = _
  rw [sz,remaining,remaining,a.advance j hj,card_union_of_disjoint (a.valid j hj).dis,
    Nat.cast_add,sub_add_eq_sub_sub]
end Calendar
def forest (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n) :=
  Cap04.edges G (univ \ B) f
theorem forest_degree {f : Fin k → Fin n} (inj : Set.InjOn f ↑B) (v : Fin n) :
    Cap04.inc (forest G B f) v ≤ G.maxDegree:= by
  let F:= G.edgeFinset
  by_cases ex : ∃ x ∈ B, f x = v
  · obtain ⟨x,hx,rfl⟩ := ex
    let U:= F.filter fun e => x ∈ e
    have sub : (forest G B f).filter (fun e => f x ∈ e) ⊆ U.image (Sym2.map f):= by
      intro e he
      obtain ⟨a,b⟩ := mem_filter.mp he
      obtain ⟨i,j,h,hi,hj,rfl⟩ := Cap04.mem_edges.mp a
      simp only [mem_sdiff,mem_univ,true_and,not_not] at hi hj
      refine mem_image.mpr ⟨s(i,j),mem_filter.mpr ⟨mem_edgeFinset.mpr h,?_⟩,rfl⟩
      rcases Sym2.mem_iff.mp b with u|u
      · exact Sym2.mem_iff.mpr (.inl (inj hx hi u))
      exact Sym2.mem_iff.mpr (.inr (inj hx hj u))
    exact ((card_le_card sub).trans card_image_le).trans
      ((Cap04.inc_graph G x).le.trans (G.degree_le_maxDegree x))
  have z : (forest G B f).filter (fun e => v ∈ e) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    obtain ⟨i,j,h,hi,hj,rfl⟩ := Cap04.mem_edges.mp a
    simp only [mem_sdiff,mem_univ,true_and,not_not] at hi hj
    rcases Sym2.mem_iff.mp b with u|u
    · exact ex ⟨i,hi,u.symm⟩
    exact ex ⟨j,hj,u.symm⟩
  simp [Cap04.inc,z]
def outMap (le : k ≤ n) (z : Ω n) (i : Fin k):= z.2.2 (Fin.castLE le i)
theorem readInj {f : ℕ → Fin k} {le : k ≤ n}
    (u : Valid p (labels le f) J D s) :
    Set.InjOn (outMap le s) ↑(D.image f):= by
  intro i hi j hj e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have b:= u.inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e
  exact Fin.ext (congrArg (fun z : Fin n => z.val) b)
theorem readBody {f : ℕ → Fin k} {le : k ≤ n}
    (l : Listing G B m f p) (sub : D ⊆ range m)
    (u : Valid p (labels le f) J D s) (F : Finset (Sym2 (Fin n)))
    (host : ∀ i j, j ∈ J i → s(i,j) ∈ F) :
    forest G (D.image f) (outMap le s) ⊆ F:= by
  have arc (x y) (hx : x ∈ D) (hy : y ∈ D) (lt : x < y) (e : G.Adj (f x) (f y)) :
      s(outMap le s (f x),outMap le s (f y)) ∈ F:= by
    have eq:= ((l.parent y (mem_range.mp (sub hy)) (by omega)).2 x lt).mp e
    subst x
    exact host _ _ (u.link y hy (by omega))
  intro e he
  obtain ⟨x,y,h,hx,hy,rfl⟩ := Cap04.mem_edges.mp he
  simp only [mem_sdiff,mem_univ,true_and,not_not] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy i j with u|u|u
  · exact arc i j hi hj u h
  · exact (h.ne (congrArg f u)).elim
  rw [Sym2.eq_swap]
  exact arc j i hj hi u h.symm
theorem fullBody {f : ℕ → Fin k} {le : k ≤ n} (t : G.IsTree) (cut : Cut G A P)
    (cover : D.image f = univ \ A) (u : Valid p (labels le f) J D s) :
    let E:= forest G (D.image f) (outMap le s)
    (↑E : Set _) = body G A (outMap le s) ∧ E.card = (univ \ A).card - 1:= by
  have inj:= readInj u
  rw [cover] at inj
  have eq : univ \ (univ \ A) = A:= by ext; simp
  simp only [forest,cover,eq]
  refine ⟨by ext; simp,?_⟩
  obtain ⟨x,hx⟩ := (prunedTree t cut).connected.nonempty
  have h:= (Cap06.oneCost cut inj t (outMap le s x)).1
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
def positions (V A : Finset ℕ):= (range V.card).filter fun i => idx V i ∈ A
theorem positions_eq (V A : Finset ℕ) : (positions V A).image (idx V) = V ∩ A:= by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_inter.mpr ⟨idx_mem _ (mem_range.mp (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩
  intro h
  obtain ⟨hx,ha⟩ := mem_inter.mp h
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (rank_mem hx),
    by rw [undo hx]; exact ha⟩,undo hx⟩
def score (g : ℕ → Fin n) (D A : Finset ℕ) (T : Finset (Fin n)) (z : Ω n) : ℝ :=
  (∑ i ∈ D ∩ A, if z.2.2 (g i) ∈ T then (1 : ℝ) else 0) +
    ((A.card : ℝ) - (D ∩ A).card)*SHst.frac (pool z) T -
    A.card * ((T.card : ℝ)/n)
theorem markedStep (b : Piece p D V r) (hg : Set.InjOn g ↑(D ∪ V))
    (hV : Set.InjOn g ↑V) (t : s.1.val < n) (u : Geometry J s V.card)
    (A : Finset ℕ) (T : Finset (Fin n)) :
    let a:= make s t (tile g V hV) b.order J u.w (outside g p r) u.v u.ok u.small u.spare
    ∀ y : Tape a.L (pool s),
    score g (D ∪ V) A T (a.next y) - score g D A T s =
      Cap08.countMark a (positions V A) (part (pool s) T) y -
      (positions V A).card * SHst.frac (pool s) T +
      ((A.card : ℝ) - ((D ∪ V) ∩ A).card) *
        (SHst.frac (pool (a.next y)) T - SHst.frac (pool s) T):= by
  intro a y
  have old (i) (hi : i ∈ D) : (a.next y).2.2 (g i) = s.2.2 (g i):= by
    apply oldLabel s (tile g V hV) y
    rw [tileImage]
    intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have eq:= hg (mem_union_right D hj) (mem_union_left V hi) e
    exact disjoint_left.mp b.dis hi (eq ▸ hj)
  have new (i) (hi : i < V.card) : (a.next y).2.2 (g (idx V i)) = (y ⟨i,hi⟩).val :=
    newLabel s (tile g V hV) y ⟨i,hi⟩
  have inj : Set.InjOn (idx V) ↑(positions V A) :=
    (idx_inj V).mono (fun _ hx => (mem_filter.mp hx).1)
  have sz : (V ∩ A).card = (positions V A).card :=
    (congrArg card (positions_eq V A)).symm.trans (card_image_of_injOn inj)
  let f:= fun (z : Ω n) i => if z.2.2 (g i) ∈ T then (1:ℝ) else 0
  have first : ∑ i ∈ D ∩ A, f (a.next y) i = ∑ i ∈ D ∩ A, f s i :=
    sum_congr rfl fun i hi => by simp only [f,old i (mem_inter.mp hi).1]
  have second : ∑ i ∈ V ∩ A, f (a.next y) i =
      Cap08.countMark a (positions V A) (part (pool s) T) y:= by
    rw [← positions_eq,sum_image inj,Cap08.countMark]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have h : i < a.L:= hi'
    simp [f,new i hi',SWlk.read,h,part]
  have dis : Disjoint (D ∩ A) (V ∩ A) :=
    b.dis.mono inter_subset_left inter_subset_left
  unfold score
  rw [union_inter_distrib_right,sum_union dis,card_union_of_disjoint dis,sz]
  dsimp only [f] at first second
  rw [first,second,Nat.cast_add]
  ring
theorem fractionFits {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (a : Move pool s) (i : I) (c : ℝ) (T : Finset (Fin n)) (ref : ℝ)
    (eq : ∀ x, Y i x = n * (SHst.frac (pool x) T - ref))
    (noise : n*a.noise ≤ c)
    (budget : ∀ y, 0 < a.q.p y →
      (part (pool s) T).card*a.w.bill a.o a.B + n*a.toll ≤ R (a.next y)-R s) :
    Cap08.Fits pool Y R a i c:= by
  refine ⟨∅,T,n,empty_subset _,by positivity,by simpa using noise,fun y hy => ⟨budget y hy,?_⟩⟩
  simp only [eq,Cap08.countMark,sum_empty,card_empty,Nat.cast_zero]
  ring
end Cap09
end
open Finset SimpleGraph Cap03 SWlk
open scoped Classical
noncomputable section
namespace Cap09
variable {n k m : ℕ} {D : Finset ℕ} {g : ℕ → Fin n} {p : ℕ → ℕ}
  {f : ℕ → Fin k} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
def roads (p : ℕ → ℕ) (g : ℕ → Fin n) (D : Finset ℕ) :=
  (D.erase 0).image fun i => s(g (p i),g i)
theorem roads_eq (l : Listing G B m f p) (sub : D ⊆ range m)
    (cl : ∀ i ∈ D, i ≠ 0 → p i ∈ D) (v : Fin k → Fin n) :
    roads p (v ∘ f) D = forest G (D.image f) v:= by
  ext e
  rw [forest,Cap04.mem_edges]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨nz,a⟩ := mem_erase.mp hi
    obtain ⟨b,c⟩ := l.parent i (mem_range.mp (sub a)) (by omega)
    exact ⟨f (p i),f i,(c _ b).mpr rfl,
      fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (cl _ a nz)),
      fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ a),rfl⟩
  have makeEdge (i j) (_hi : i ∈ D) (hj : j ∈ D) (lt : i < j) (e : G.Adj (f i) (f j)) :
      s(v (f i),v (f j)) ∈ roads p (v ∘ f) D:= by
    have eq:= ((l.parent j (mem_range.mp (sub hj)) (by omega)).2 i lt).mp e
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨by omega,hj⟩,by simp only [Function.comp_apply,← eq]⟩
  rintro ⟨x,y,h,hx,hy,rfl⟩
  simp only [mem_sdiff,mem_univ,true_and,not_not] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy i j with u|u|u
  · exact makeEdge i j hi hj u h
  · exact (h.ne (congrArg f u)).elim
  rw [Sym2.eq_swap]
  exact makeEdge j i hj hi u h.symm
def direction (p : ℕ → ℕ) (g : ℕ → Fin n) (D : Finset ℕ) (x y : Fin n) (i : ℕ) :=
  i ∈ D ∧ g (p i) = x ∧ g i = y
theorem noRepeat (h : Set.InjOn g ↑D) (cl : ∀ i ∈ D, i ≠ 0 → p i ∈ D ∧ p i < i) :
    Set.InjOn (fun i => s(g (p i),g i)) ↑(D.erase 0):= by
  intro i hi j hj e
  obtain ⟨a,b⟩ := mem_erase.mp hi
  obtain ⟨c,d⟩ := mem_erase.mp hj
  obtain ⟨pi,li⟩ := cl i b a
  obtain ⟨pj,lj⟩ := cl j d c
  rcases Sym2.eq_iff.mp e with ⟨_,eq⟩|⟨e₁,e₂⟩
  · exact h b d eq
  have u:= h pi d e₁
  have v:= h b pj e₂
  omega
theorem bothWays (sub : D ⊆ range m) (h : Set.InjOn g ↑D)
    (cl : ∀ i ∈ D, i ≠ 0 → p i ∈ D ∧ p i < i) (x y : Fin n) (ne : x ≠ y) :
    (if s(x,y) ∈ roads p g D then (1:ℝ) else 0) =
      ∑ i ∈ (range m).erase 0, ((if direction p g D x y i then (1:ℝ) else 0) +
        (if direction p g D y x i then (1:ℝ) else 0)):= by
  have eq : (if s(x,y) ∈ roads p g D then (1:ℝ) else 0) =
      ∑ e ∈ roads p g D, if e = s(x,y) then (1:ℝ) else 0:= by simp
  rw [eq,roads,sum_image (noRepeat h cl)]
  have sm : D.erase 0 ⊆ (range m).erase 0:= erase_subset_erase 0 sub
  rw [← sum_subset sm (f:= fun i => (if direction p g D x y i then (1:ℝ) else 0) +
    (if direction p g D y x i then (1:ℝ) else 0)) (by
      intro i hi he
      have no : i ∉ D:= fun u => he (mem_erase.mpr ⟨(mem_erase.mp hi).1,u⟩)
      simp [direction,no])]
  apply sum_congr rfl
  intro i hi
  simp only [direction,(mem_erase.mp hi).2,true_and,Sym2.eq_iff]
  by_cases e : g (p i) = x
  · simp [e,ne]
  simp [e]
variable {Z : Type} [Fintype Z]
theorem edgeSum (q : Law Z) (v : Z → ℕ → Fin n) (W : Z → Finset ℕ)
    (valid : ∀ z, 0 < q.p z → W z ⊆ range m ∧ Set.InjOn (v z) ↑(W z) ∧
      ∀ i ∈ W z, i ≠ 0 → p i ∈ W z ∧ p i < i) (x y : Fin n) (ne : x ≠ y) :
    (Cap08.draw q).mean (Cap07.Draw.edge (fun z => roads p (v z) (W z)) x y) =
    ∑ i ∈ (range m).erase 0, (SEdg.mass q.p (fun z => direction p (v z) (W z) x y i) +
      SEdg.mass q.p (fun z => direction p (v z) (W z) y x i)):= by
  unfold Cap07.Draw.mean Cap07.Draw.edge Cap08.draw SEdg.mass
  simp only [← sum_add_distrib]
  rw [sum_comm (s:= (range m).erase 0)]
  apply sum_congr rfl
  intro z _
  rcases (q.pos z).eq_or_lt with a|a
  · simp [← a]
  obtain ⟨sub,h,cl⟩ := valid z a
  rw [bothWays sub h cl x y ne,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [mul_add,mul_ite]
theorem connectorBound (q : Law Z) (prior : Z → Prop) (u : Z → ℝ) (a b : ℝ)
    (hb : 0 ≤ b) (paid : SEdg.mass q.p prior ≤ a)
    (localCap : ∀ z, 0 < q.p z → prior z → u z ≤ b) :
    mean q (fun z => if prior z then u z else 0) ≤ a*b:= by
  apply le_trans _ (mul_le_mul_of_nonneg_right paid hb)
  rw [SEdg.mass,sum_mul]
  apply sum_le_sum
  intro z _
  rcases (q.pos z).eq_or_lt with h|h
  · simp [← h]
  by_cases e : prior z
  · simpa [e] using mul_le_mul_of_nonneg_left (localCap z h e) h.le
  simp [e]
end Cap09
end
open Finset SSt StarLocal SRun SHst SWlk SStop
open scoped Classical
noncomputable section
namespace Cap09
variable {n m d K : ℕ} {g : ℕ → Fin n} {p : ℕ → ℕ}
  {J : Fin n → Finset (Fin n)} {S : Finset ℕ} {I : Type}
def select (J : Fin n → Finset (Fin n)) (s : Ω n) (L : ℕ) (ρ β θ : ℝ) (c : ℕ) :
    Option (Geometry J s L) :=
  if h : ∃ a : Geometry J s L, a.w.D = ρ ∧ a.w.θ = θ ∧ a.w.β = β ∧ a.w.k = c
  then some h.choose else none
theorem selection {s : Ω n} {L c : ℕ} {ρ β θ : ℝ} {u : Geometry J s L}
    (h : select J s L ρ β θ c = some u) :
    u.w.D = ρ ∧ u.w.θ = θ ∧ u.w.β = β ∧ u.w.k = c:= by
  unfold select at h
  split at h
  · rename_i e
    rw [← Option.some.inj h]
    exact e.choose_spec
  contradiction
namespace Calendar
variable (a : Calendar p d K S m)
def chooseAt (J : Fin n → Finset (Fin n)) (ρ β η : ℝ) (b : ℕ → ℝ) (c : ℕ → ℕ)
    (j : ℕ) (s : Ω n) : Option (Geometry J s (a.block j).card) :=
  select J s _ ρ β (η+b j) (c j)
theorem canChoose (hg : Set.InjOn g ↑S) (half : 2*S.card ≤ n) (large : 2*(1+d*K) < n)
    (Y : I → Ω n → ℝ) (R : Ω n → ℝ) (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (ref : Fin n ⊕ (Fin n × Fin n) → ℝ) (ρ β η : ℝ) (b : ℕ → ℝ) (c : ℕ → ℕ)
    (db : 0 < β) (low : ∀ j < m, β ≤ ρ-(η+b j))
    (base : ∀ x, |ref (.inl x) - ρ| ≤ η)
    (code : ∀ j < m, ∀ x y, (c j : ℝ) ≤ (ref (.inr (x,y))-b j)*a.remaining n j)
    (ok : ∀ j < m, ∀ s : Ω n, s.1.val = j → ¬bad Y R s →
      ∀ i, |SHst.frac (pool s) (test J i) - ref i| ≤ b j)
    (small : ∀ j < m, SEdg.pairs (a.block j).card*(1/(β * a.remaining n j)) < 1) :
    a.available (g:= g) (a.chooseAt J ρ β η b c) Y R:= by
  intro j hj s clk u good
  have sub:= a.bound hj.le
  have bd:= card_le_card sub
  have hi:= a.high j hj
  have room:= u.room (hg.mono (fun _ h => sub h))
  have sz : ((pool s).card : ℝ) = a.remaining n j:= by
    rw [room,remaining,Nat.cast_sub (by omega)]
  have w : size (pool s) = a.remaining n j:= by simpa [size] using sz
  have h : (a.block j).card < (pool s).card:= by omega
  have ex:= geometry (s:= s) (L:= (a.block j).card) sym ref ρ β η (b j) (c j)
    (by exact_mod_cast (show 0 < (pool s).card by omega)) db (low _ hj) base
    (by rw [sz]; exact code _ hj) (ok j hj s clk good)
    (by rw [w]; exact small j hj) (by simpa [size] using h)
  exact ⟨ex.choose,by rw [chooseAt,select,dif_pos ex]⟩
theorem fitsTest (hg : Set.InjOn g ↑S)
    (pick : ∀ j (s : Ω n), Option (Geometry J s (a.block j).card))
    (Y : I → Ω n → ℝ) (R : Ω n → ℝ) (i : I) (A : Finset ℕ) (T : Finset (Fin n))
    (eq : ∀ z, Y i z = score g (a.past z.1.val) A T z)
    {j : ℕ} {s : Ω n} {u : Move pool s} (h : a.generator hg pick j s = some u)
    (c : ℝ) :
    let r:= (A.card : ℝ) - (a.past (j+1) ∩ A).card
    (positions (a.block j) A).card + r*u.noise ≤ c →
    (∀ y, 0 < u.q.p y →
      (part (pool s) T).card*u.w.bill u.o u.B + r*u.toll ≤ R (u.next y)-R s) →
    Cap08.Fits pool Y R u i c:= by
  unfold generator at h
  split at h
  · rename_i guard
    obtain ⟨hj,clk,le,_⟩ := guard
    cases sel : pick j s with
    | none => simp [sel] at h
    | some v =>
      rw [sel,Option.map_some] at h
      obtain rfl:= Option.some.inj h
      intro r noise step
      refine ⟨positions (a.block j) A,T,r,filter_subset _ _,sub_nonneg.mpr
        (Nat.cast_le.mpr (card_le_card inter_subset_right)),noise,fun y hy => ⟨step y hy,?_⟩⟩
      have sub : a.past j ∪ a.block j ⊆ S:= by rw [← a.advance j hj]; exact a.bound hj
      have key:= markedStep (a.valid j hj) (hg.mono (fun _ m => sub m))
        (a.onBlock hg hj) (by omega) v A T y
      have next : ((a.insertMove j hj s (by omega) v hg).next y).1.val = j+1 :=
        congrArg Nat.succ clk
      dsimp only [r]
      rw [eq,eq,next]
      simp only [clk,a.advance j hj]
      exact key
  contradiction
end Calendar
end Cap09
end
namespace Cap09
open Finset SWlk
open scoped Classical
noncomputable section
variable {Z : Type} [Fintype Z] {m n : ℕ} {p : ℕ → ℕ}
theorem normalize (M E N : ℝ) (hn : 1 < N) (he : 0 < E) :
    2*M/((E/(N*(N-1)/2))*N^2) = M/E-(M/E)/N:= by
  have hn' : 0 < N:= by linarith
  have h : 0 < N-1:= by linarith
  field_simp
theorem crossError (q : Law Z) (prior : Z → Prop) (u : Z → ℝ) (a b D N : ℝ)
    (hd : 0 < D) (hn : 0 < N) (hb : 0 ≤ b)
    (paid : SEdg.mass q.p prior ≤ a/N)
    (law : ∀ z, 0 < q.p z → prior z → u z ≤ b/N)
    (pos : ∀ z, 0 ≤ u z) :
    |mean q (fun z => if prior z then u z else 0) - 1/(D*N^2)| ≤
      max (a*b) (1/D) / N^2:= by
  have hi:= connectorBound q prior u (a/N) (b/N) (div_nonneg hb hn.le) paid law
  have lo : 0 ≤ mean q (fun z => if prior z then u z else 0) :=
    by
      unfold mean
      apply sum_nonneg
      intro z _
      exact mul_nonneg (q.pos z) (by by_cases hj : prior z <;> simp [hj,pos])
  rw [div_mul_div_comm,← sq] at hi
  have div : 1/(D*N^2) = (1/D)/N^2:= by rw [div_div]
  rw [div,abs_le]
  have x:= div_le_div_of_nonneg_right (le_max_left (a*b) (1/D)) (sq_nonneg N)
  have y:= div_le_div_of_nonneg_right (le_max_right (a*b) (1/D)) (sq_nonneg N)
  have z : 0 ≤ (1/D)/N^2:= by positivity
  constructor <;> linarith
end
end Cap09
open Finset
open scoped Classical
noncomputable section
namespace Cap09.Calendar
variable {p : ℕ → ℕ} {d K m : ℕ} {S : Finset ℕ} (a : Calendar p d K S m)
def timeOf (x : ↥S) : ℕ:= (a.moment x.val x.property).exists.choose
theorem timed (x : ↥S) : a.timeOf x < m ∧ x.val ∈ a.block (a.timeOf x) :=
  (a.moment x.val x.property).exists.choose_spec
theorem past_iff {j : ℕ} (hj : j ≤ m) (x : ↥S) : x.val ∈ a.past j ↔ a.timeOf x < j:= by
  obtain ⟨u,v⟩ := a.timed x
  constructor
  · intro h
    by_contra! e
    exact disjoint_left.mp (a.valid _ u).dis (a.mono e u.le h) v
  intro lt
  exact a.mono lt hj (a.enters u v)
variable {H : Type} (J : H → H → Prop)
end Cap09.Calendar
end
namespace Cap09
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {k m d K q : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
  {p : ℕ → ℕ} {f : ℕ → Fin k} {H : Type}
end
end Cap09
open Finset SimpleGraph Cap03 SSt SRun SWlk SStop
open scoped Classical
noncomputable section
namespace Cap09.Calendar
variable {n k d K m r : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
    {p : ℕ → ℕ} {f : ℕ → Fin k} {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)}
    (a : Calendar p d K (range r) m)
def shown (g : ℕ → Fin n) (J : Fin n → Finset (Fin n)) (z : Ω n) :=
  if z.1.val ≤ m ∧ Valid p g J (a.past z.1.val) z then a.past z.1.val else ∅
theorem visible (z : Ω n) :
    a.shown g J z ⊆ range r ∧ Valid p g J (a.shown g J z) z ∨ a.shown g J z = ∅ := by
  unfold shown
  split
  · rename_i h; exact .inl ⟨a.bound h.1,h.2⟩
  exact .inr rfl
theorem readable (hg : Set.InjOn g ↑(range r)) (l : Listing G B r f p) (z : Ω n) :
    a.shown g J z ⊆ range r ∧ Set.InjOn (z.2.2 ∘ g) ↑(a.shown g J z) ∧
      ∀ i ∈ a.shown g J z, i ≠ 0 → p i ∈ a.shown g J z ∧ p i < i:= by
  unfold shown
  split
  · rename_i h
    have sub:= a.bound h.1
    refine ⟨sub,?_,fun i hi ne =>
      ⟨a.closed h.1 i hi ne,(l.parent i (mem_range.mp (sub hi)) (by omega)).1⟩⟩
    intro i hi j hj e
    exact hg (sub hi) (sub hj) (h.2.inj (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) e)
  simp
theorem legalEdges (le : k ≤ n) (l : Listing G B r f p) (deg : G.maxDegree ≤ d)
    (F : Finset (Sym2 (Fin n))) (host : ∀ i j, j ∈ J i → s(i,j) ∈ F) (z : Ω n) :
    let D:= a.shown (labels le f) J z
    let E:= roads p (z.2.2 ∘ labels le f) D
    E ⊆ F ∧ ∀ i, Cap04.inc E i ≤ d:= by
  intro D E
  have v:= a.readable (J:= J) (l.labelsInj le) l z
  have eq : E = forest G (D.image f) (outMap le z) :=
    roads_eq l v.1 (fun i hi ne => (v.2.2 i hi ne).1) (outMap le z)
  rcases a.visible (g:= labels le f) (J:= J) z with ⟨sub,h⟩|h
  · rw [eq]
    exact ⟨readBody l sub h F host,fun i => (forest_degree (G:= G) (readInj h) i).trans deg⟩
  have e : E = ∅ := by simp [E,D,h,roads]
  simp [e,Cap04.inc]
variable {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (pick : ∀ j (s : Ω n), Option (Geometry J s (a.block j).card))
theorem observed (hg : Set.InjOn g ↑(range r)) (hn : m ≤ n)
    (ready : a.available (g:= g) pick Y R) (j : ℕ) (hj : j ≤ m) (z : Ω n)
    (pos : 0 < (Cap08.dist (process pool (a.generator hg pick)) Y R (initial n) j).p z) :
    a.shown g J z = a.past z.1.val ∧
      (¬bad Y R z → a.shown g J z = a.past j):= by
  obtain ⟨b,h,c⟩ := a.supported hg pick Y R hn ready j hj z pos
  rw [shown,if_pos ⟨b.trans hj,h⟩]
  exact ⟨rfl,fun good => congrArg a.past (c good)⟩
theorem terminalBody {A : Finset (Fin k)} {P : Fin k → Fin k}
    (le : k ≤ n) (t : G.IsTree) (cut : Cut G A P) (l : Listing G B r f p)
    (cov : (range r).image f = univ \ A) (hn : m ≤ n)
    (ready : a.available (g:= labels le f) pick Y R) (z : Ω n)
    (pos : 0 < (Cap08.dist (process pool (a.generator (l.labelsInj le) pick)) Y R (initial n) m).p z)
    (good : ¬bad Y R z) :
    let E:= roads p (z.2.2 ∘ labels le f) (a.shown (labels le f) J z)
    (↑E : Set _) = body G A (outMap le z) ∧ E.card = (univ \ A).card - 1:= by
  intro E
  obtain ⟨_,h,c⟩ := a.supported (l.labelsInj le) pick Y R hn ready m le_rfl z pos
  have cov' : (a.past z.1.val).image f = univ \ A:= by rw [c good,a.finish,cov]
  have eq : E = forest G ((a.past z.1.val).image f) (outMap le z):= by
    unfold E
    rw [(a.observed Y R pick (l.labelsInj le) hn ready m le_rfl z pos).1]
    have le' := (c good).le
    exact roads_eq l (a.bound le') (a.closed le') (outMap le z)
  rw [eq]
  exact fullBody t cut cov' h
end Cap09.Calendar
end
open Finset SSt SRun SWlk SStop
open scoped Classical
noncomputable section
namespace Cap09.Calendar
variable {n d K m r : ℕ} {p : ℕ → ℕ} {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)}
    (a : Calendar p d K (range r) m)
    (hg : Set.InjOn g ↑(range r))
    (pick : ∀ j (s : Ω n), Option (Geometry J s (a.block j).card))
    {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (hn : m ≤ n) (ready : a.available (g:= g) pick Y R)
abbrev kernel:= process pool (a.generator hg pick)
abbrev lawAt:= Cap08.dist (a.kernel hg pick) Y R (initial n)
include hn ready in
theorem transfer {j : ℕ} (hj : j < m) (s z : Ω n)
    (pos : 0 < (a.lawAt hg pick Y R j).p s) (good : ¬bad Y R s)
    (step : 0 < (a.kernel hg pick j s).p z) :
    a.shown g J s = a.past j ∧ a.shown g J z = a.past (j+1) ∧
      ∀ i ∈ a.past j, z.2.2 (g i) = s.2.2 (g i):= by
  obtain ⟨_,v,c⟩ := a.supported hg pick Y R hn ready j hj.le s pos
  have clk:= c good
  rw [clk] at v
  obtain ⟨u,sel⟩ := ready j hj s clk v good
  unfold kernel at step
  rw [process,a.actual hg pick hj hn clk v u sel] at step
  have un : a.past j ∪ a.block j ⊆ range r:= by rw [← a.advance j hj]; exact a.bound hj
  obtain ⟨t,v',old⟩ := advanceValid (a.valid j hj) (hg.mono (fun _ h => un h))
    (a.onBlock hg hj) v (a.closed hj.le) (by omega) u.w u.host u.v u.ok
    u.small u.spare z step
  rw [clk] at t
  rw [← a.advance j hj] at v'
  refine ⟨(a.observed Y R pick hg hn ready j hj.le s pos).2 good,?_,old⟩
  rw [shown,t,if_pos ⟨hj,v'⟩]
include hn ready in
theorem expose (i : ↥(range r)) (E : Ω n → Prop)
    (locality : ∀ s z : Ω n, (∀ u ∈ a.past (a.timeOf i+1),
      z.2.2 (g u) = s.2.2 (g u)) → (E z ↔ E s))
    (h : ℕ) (ht : a.timeOf i < h) (hm : h ≤ m) :
    SEdg.mass (a.lawAt hg pick Y R h).p (fun z => i.val ∈ a.shown g J z ∧ E z) =
      Cap08.flux (a.kernel hg pick) Y R (initial n) (fun _ => True)
        (fun s => SEdg.mass (a.kernel hg pick (a.timeOf i) s).p E) (a.timeOf i):= by
  let F:= fun z : Ω n => @ite ℝ (i.val ∈ a.shown g J z ∧ E z) (Classical.propDecidable _) 1 0
  let P:= fun j s => if j = a.timeOf i then SEdg.mass (a.kernel hg pick j s).p E else 0
  have zero : F (initial n) = 0:= by
    have t : (initial n).1.val = 0:= rfl
    simp [F,shown,t,a.start]
  rw [mass_mean]
  change mean (a.lawAt hg pick Y R h) F = _
  rw [← sub_zero (mean (a.lawAt hg pick Y R h) F),← zero]
  unfold lawAt
  rw [Cap08.terminal _ _ _ _ (fun _ _ => True) P F h]
  · rw [sum_eq_single_of_mem (a.timeOf i) (mem_range.mpr ht)]
    · simp [P]
    intro j _ ne
    simp [Cap08.flux,P,ne]
  intro j hj s pos good
  have rewriteP : P j s = mean (a.kernel hg pick j s)
      (fun z => if j = a.timeOf i then (if E z then (1:ℝ) else 0) else 0):= by
    by_cases b : j = a.timeOf i
    · simp [P,b,mass_mean]
    simp [P,b,mean]
  rw [if_pos trivial,rewriteP]
  unfold mean
  apply sum_congr rfl
  intro z _
  rcases ((a.kernel hg pick j s).pos z).eq_or_lt with hz|hz
  · simp [← hz]
  obtain ⟨old,new,same⟩ := a.transfer hg pick Y R hn ready (hj.trans_le hm) s z pos good hz
  have hl:= hj.trans_le hm
  simp only [F,new,old,a.past_iff hl i,a.past_iff hl.le i]
  rcases lt_trichotomy j (a.timeOf i) with e|e|e
  · simp [e.ne,show ¬a.timeOf i < j+1 by omega,show ¬a.timeOf i < j by omega]
  · subst j; by_cases ex : E z <;> simp [ex]
  have eq:= locality s z (fun u hu => same u (a.mono e hl.le hu))
  by_cases ex : E s <;> simp [ex,e.ne',e,show a.timeOf i < j+1 by omega,eq]
include hn ready in
theorem oneExposure (i : ↥(range r)) (x : Fin n) (h : ℕ) (ht : a.timeOf i < h) (hm : h ≤ m) :
    SEdg.mass (a.lawAt hg pick Y R h).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g i.val) = x) =
      Cap08.flux (a.kernel hg pick) Y R (initial n) (fun _ => True)
        (fun s => SEdg.mass (a.kernel hg pick (a.timeOf i) s).p
          (fun z => z.2.2 (g i.val) = x)) (a.timeOf i):= by
  refine a.expose hg pick Y R hn ready i _ ?_ h ht hm
  intro s z eq
  rw [eq i.val (a.enters (a.timed i).1 (a.timed i).2)]
include hn ready in
theorem twoExposure (i : ↥(range r)) (u : ℕ) (hu : u ∈ a.past (a.timeOf i+1))
    (x y : Fin n) :
    SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g u) = x ∧ z.2.2 (g i.val) = y) =
      Cap08.flux (a.kernel hg pick) Y R (initial n) (fun _ => True)
        (fun s => SEdg.mass (a.kernel hg pick (a.timeOf i) s).p
          (fun z => z.2.2 (g u) = x ∧ z.2.2 (g i.val) = y)) (a.timeOf i):= by
  refine a.expose hg pick Y R hn ready i _ ?_ m (a.timed i).1 le_rfl
  intro s z eq
  rw [eq _ hu,eq i.val (a.enters (a.timed i).1 (a.timed i).2)]
include hn ready in
theorem connectorMass (i u : ↥(range r)) (early : a.timeOf u < a.timeOf i)
    (x y : Fin n) :
    let j:= a.timeOf i
    let prior:= fun s : Ω n => u.val ∈ a.shown g J s ∧ s.2.2 (g u.val) = x
    let localHit:= fun s : Ω n => SEdg.mass (a.kernel hg pick j s).p (fun z => z.2.2 (g i.val) = y)
    SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g u.val) = x ∧ z.2.2 (g i.val) = y) =
      mean (a.lawAt hg pick Y R j)
        (fun s => @ite ℝ (prior s) (Classical.propDecidable _) (if bad Y R s then 0 else localHit s) 0):= by
  intro j prior localHit
  have hj:= (a.timed i).1
  have past:= (a.past_iff hj.le u).mpr early
  rw [a.twoExposure hg pick Y R hn ready i u.val (a.mono (Nat.le_succ _) hj past) x y]
  unfold Cap08.flux Cap08.aliveAt
  rw [← StarBridge.restrictSum]
  unfold StarPairs.alive
  rw [sum_filter]
  unfold mean
  apply sum_congr rfl
  intro s _
  by_cases b : bad Y R s
  · by_cases b1 : prior s <;> simp [b,b1]
  rcases ((a.lawAt hg pick Y R j).pos s).eq_or_lt with h|h
  · have hz : (Cap08.dist (a.kernel hg pick) Y R (initial n) (a.timeOf i)).p s = 0:= h.symm
    simp [lawAt,j,Cap08.dist] at hz ⊢
    simp [hz]
  simp only [b,not_false_eq_true,and_self,if_true,if_false]
  have eq:= (a.observed Y R pick hg hn ready j hj.le s h).2 b
  have hp : prior s ↔ s.2.2 (g u.val) = x:= by simp [prior,eq,past,j]
  apply congrArg (fun t : ℝ => (a.lawAt hg pick Y R j).p s * t)
  simp only [hp,localHit,SEdg.mass]
  by_cases old : s.2.2 (g u.val) = x
  · rw [if_pos old]
    apply sum_congr rfl
    intro z _
    rcases ((a.kernel hg pick j s).pos z).eq_or_lt with f|f
    · unfold j at f; simp [← f,j]
    have v:= (a.transfer hg pick Y R hn ready hj s z h b f).2.2 u.val past
    simp [v,old,j]
  rw [if_neg old]
  apply sum_eq_zero
  intro z _
  rcases ((a.kernel hg pick j s).pos z).eq_or_lt with f|f
  · unfold j at f; simp [← f]
  have v:= (a.transfer hg pick Y R hn ready hj s z h b f).2.2 u.val past
  simp [v,old]
include hn ready in
theorem connectorError (i u : ↥(range r)) (early : a.timeOf u < a.timeOf i)
    (x y : Fin n) (A B D : ℝ) (hd : 0 < D) (hn' : 0 < (n : ℝ)) (hb : 0 ≤ B)
    (paid : SEdg.mass (a.lawAt hg pick Y R m).p
      (fun s => u.val ∈ a.shown g J s ∧ s.2.2 (g u.val) = x) ≤ A / n)
    (localBound : ∀ s, 0 < (a.lawAt hg pick Y R (a.timeOf i)).p s → ¬bad Y R s →
      s.2.2 (g u.val) = x →
        SEdg.mass (a.kernel hg pick (a.timeOf i) s).p (fun z => z.2.2 (g i.val) = y) ≤ B/n) :
    |SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g u.val) = x ∧ z.2.2 (g i.val) = y)
        - 1/(D*n^2)| ≤ max (A*B) (1/D) / (n : ℝ)^2:= by
  rw [a.connectorMass hg pick Y R hn ready i u early x y]
  refine crossError (a.lawAt hg pick Y R (a.timeOf i))
    (fun s => u.val ∈ a.shown g J s ∧ s.2.2 (g u.val) = x)
    (fun s => if bad Y R s then 0 else
      SEdg.mass (a.kernel hg pick (a.timeOf i) s).p (fun z => z.2.2 (g i.val) = y))
    A B D n hd hn' hb ?_ ?_ ?_
  · rw [a.oneExposure hg pick Y R hn ready u x _ early (a.timed i).1.le,
        ← a.oneExposure hg pick Y R hn ready u x m (a.timed u).1 le_rfl]
    exact paid
  · intro s pos prior
    split
    · exact div_nonneg hb hn'.le
    next h => exact localBound s pos h prior.2
  intro s
  split
  · exact le_rfl
  unfold SEdg.mass
  apply sum_nonneg
  intro z _
  split
  · exact (a.kernel hg pick (a.timeOf i) s).pos z
  exact le_rfl
end Cap09.Calendar
end
open Finset SSt SRun SWlk SStop
open scoped Classical
noncomputable section
namespace Cap09
variable {n d K m r : ℕ} {p : ℕ → ℕ} {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)}
theorem samplePoint {s : Ω n} (u : Move pool s) (i : Fin u.L) (x : Fin n)
    (small : SEdg.pairs u.L*u.w.r ≤ 1/2) :
    SEdg.mass u.q.p (fun t => (t i).val = x) ≤ 2*u.w.r:= by
  have hr : 0 ≤ u.w.r:= (one_div_pos.mpr (mul_pos u.w.db u.w.pos)).le
  by_cases h : x ∈ pool s
  · let y : ↥(pool s):= ⟨x,h⟩
    have eq : (fun t : Tape u.L (pool s) => (t i).val = x) =
        fun t => SWlk.read u.v i.val t = y:= by
      funext t
      simp [SWlk.read,i.isLt,y,Subtype.ext_iff]
    rw [eq,Move.q,StarLocal.Window.sample,accepted_law]
    let q:= u.w.raw u.o u.v u.ρ
    have cap:= u.w.limit u.o u.v u.ρ u.cap
    have bd:= cap i.val i.isLt (fun _ => True) (fun _ => y)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    have raw : SEdg.mass q.p (fun t => SWlk.read u.v i.val t = y) ≤ u.w.r:= by
      have eq1 : SEdg.mass q.p (fun _ => True) = 1:= by simp [SEdg.mass,q.total]
      change SEdg.mass q.p _ ≤ SEdg.mass q.p _ * _ at bd
      simpa only [true_and,eq1,one_mul] using bd
    have pay:= (abs_le.mp (SEdg.one_after_rejection q.pos q.total hr cap
      u.small _ i.isLt y)).2
    have cost : u.w.r*(SEdg.pairs u.L*u.w.r)/(1-SEdg.pairs u.L*u.w.r) ≤ u.w.r:= by
      apply (div_le_iff₀ (sub_pos.mpr u.small)).mpr
      exact mul_le_mul_of_nonneg_left (by linarith only [small]) hr
    exact (sub_le_iff_le_add.mp pay).trans ((add_le_add cost raw).trans (two_mul u.w.r).ge)
  have eq : SEdg.mass u.q.p (fun t => (t i).val = x) = 0:= by
    apply sum_eq_zero
    intro t _
    have ne : (t i).val ≠ x:= fun e => h (e ▸ (t i).property)
    simp [ne]
  rw [eq]
  positivity
namespace Calendar
variable (a : Calendar p d K (range r) m)
    (hg : Set.InjOn g ↑(range r))
    (pick : ∀ j (s : Ω n), Option (Geometry J s (a.block j).card))
    {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (hn : m ≤ n) (ready : a.available (g:= g) pick Y R)
    (C : ℝ)
    (cost : ∀ j < m, ∀ s : Ω n, ¬bad Y R s → ∀ u, pick j s = some u →
      SEdg.pairs (a.block j).card * u.w.r ≤ 1/2 ∧ 2*u.w.r ≤ C/n)
include hn ready cost in
theorem stepPoint (i : ↥(range r)) (x : Fin n) (s : Ω n)
    (pos : 0 < (a.lawAt hg pick Y R (a.timeOf i)).p s) (good : ¬bad Y R s) :
    SEdg.mass (a.kernel hg pick (a.timeOf i) s).p (fun z => z.2.2 (g i.val) = x) ≤ C/n:= by
  obtain ⟨hj,mem⟩ := a.timed i
  obtain ⟨_,v,c⟩ := a.supported hg pick Y R hn ready _ hj.le s pos
  have clk:= c good
  rw [clk] at v
  obtain ⟨u,sel⟩ := ready _ hj s clk v good
  obtain ⟨sm,bd⟩ := cost _ hj s good u sel
  let b:= tile g _ (a.onBlock hg hj)
  have hb : g i.val ∈ univ.image b:= by
    rw [show univ.image b = _ from tileImage (a.onBlock hg hj)]
    exact mem_image_of_mem g mem
  obtain ⟨k,_,e⟩ := mem_image.mp hb
  let w:= a.insertMove (a.timeOf i) hj s (by omega) u hg
  have atK : ∀ t, (w.next t).2.2 (g i.val) = (t k).val:= by
    intro t
    exact (congrArg (place s b t) e.symm).trans (newLabel s b t k)
  unfold kernel
  rw [process,a.actual hg pick hj hn clk v u sel]
  change SEdg.mass w.step.p _ ≤ _
  rw [mass_mean,Move.step,pushmean]
  refine le_trans (le_of_eq ?_) ((samplePoint w k x sm).trans bd)
  rw [mass_mean]
  unfold mean
  apply sum_congr rfl
  intro t _
  by_cases ex : (t k).val = x <;> simp [atK,ex]
theorem pointLive (y : I → Ω n → ℝ) (b : Ω n → ℝ) (A : Ω n → Prop) (s : Ω n)
    (h : s ∈ StarPairs.alive y b A) : ¬bad y b s:= (mem_filter.mp h).2.2
include hn ready cost in
theorem terminalPoint (i : ↥(range r)) (x : Fin n) (hc : 0 ≤ C) :
    SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g i.val) = x) ≤ C/n:= by
  rw [a.oneExposure hg pick Y R hn ready i x m (a.timed i).1 le_rfl]
  let q:= a.lawAt hg pick Y R (a.timeOf i)
  have e:= mean_const q (C/n)
  refine le_trans ?_ e.le
  unfold Cap08.flux mean
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (Cap08.aliveAt (a.kernel hg pick) Y R (initial n) (fun _ => True) (a.timeOf i))) ?_)
  · apply sum_le_sum
    intro s h
    obtain ⟨live,pos⟩ := mem_filter.mp h
    exact mul_le_mul_of_nonneg_left
      (a.stepPoint hg pick Y R hn ready C cost i x s pos (pointLive Y R (fun _ => True) s live)) (q.pos s)
  intro s _ _
  exact mul_nonneg (q.pos s) (div_nonneg hc (by positivity))
include hn ready cost in
theorem uniformConnector (i u : ↥(range r)) (early : a.timeOf u < a.timeOf i)
    (x y : Fin n) (D : ℝ) (hd : 0 < D) (hn' : 0 < (n : ℝ)) (hc : 0 ≤ C) :
    |SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g u.val) = x ∧ z.2.2 (g i.val) = y)
        - 1/(D*n^2)| ≤ max (C*C) (1/D) / (n : ℝ)^2 :=
  a.connectorError hg pick Y R hn ready i u early x y C C D hd hn' hc
    (a.terminalPoint hg pick Y R hn ready C cost u x hc)
    (fun s pos good _ => a.stepPoint hg pick Y R hn ready C cost i y s pos good)
end Calendar
end Cap09
end
open Finset SSt SRun SWlk SStop StarLocal Cap08 Cap09
open scoped Classical
noncomputable section
namespace Cap10
variable {n : ℕ} {s : Ω n}
theorem charge (a : Move pool s) (i : ℕ) (ht : 0 ≤ a.w.θ) :
    arcCost a i ≤ a.w.r * vertexCost a (a.o.par i):= by
  have b:= a.w.db
  have m:= a.w.pos
  have d : a.w.β ≤ a.w.D:= by linarith [a.w.low]
  have h : a.w.β ≤ 1:= by
    apply le_of_mul_le_mul_right _ m
    rw [one_mul]
    exact (a.w.deg a.v).trans (by exact_mod_cast card_le_univ _)
  have rel : 0 ≤ a.w.rel a.o a.B (a.o.par i) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (a.w.delta_le a.v)) _) a.bpos
  have e : a.w.β * (a.w.θ/a.w.D) ≤ a.w.θ:= by
    rw [← mul_div_assoc,div_le_iff₀ (b.trans_le d),mul_comm a.w.θ]
    exact mul_le_mul_of_nonneg_right d ht
  have hh:= mul_le_mul_of_nonneg_right h rel
  have h1 : (a.w.rel a.o a.B (a.o.par i) + a.w.θ/a.w.D)/vol a.w.N ≤
      a.w.r * a.w.err a.o a.B (a.o.par i):= by
    refine (div_le_div_of_nonneg_left (add_nonneg rel (div_nonneg ht (b.le.trans d)))
      (mul_pos b (pow_pos m 2)) a.w.volume.1).trans ?_
    rw [Window.err,Window.r]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right d ht]
  unfold arcCost vertexCost
  rw [mul_add]
  exact add_le_add (le_of_eq (by ring)) h1
theorem total (a : Move pool s) :
    ∑ i ∈ range a.L, vertexCost a i = a.w.bill a.o a.B:= by
  simp [vertexCost,Window.bill,sum_add_distrib]
theorem chargeSum (a : Move pool s) (ht : 0 ≤ a.w.θ) (d : ℕ)
    (deg : ∀ k ∈ range a.L, (((range a.L).erase 0).filter fun i => a.o.par i = k).card ≤ d) :
    ∑ i ∈ (range a.L).erase 0, arcCost a i ≤ d * a.w.r * a.w.bill a.o a.B:= by
  have hr : 0 ≤ a.w.r:= (one_div_pos.mpr (mul_pos a.w.db a.w.pos)).le
  have nn (k : ℕ) : 0 ≤ vertexCost a k:= by
    have rel : 0 ≤ a.w.rel a.o a.B k :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (a.w.delta_le a.v)) _) a.bpos
    have sm:= sub_pos.mpr a.small
    have z : 0 ≤ SEdg.pairs a.L:= sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    unfold vertexCost Window.err
    positivity
  rw [← total, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g:= a.o.par) (t:= range a.L)
    (fun i hi => mem_range.mpr ((a.o.prior i (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
      (mem_range.mp (mem_erase.mp hi).2)).trans (mem_range.mp (mem_erase.mp hi).2)))]
  apply sum_le_sum
  intro k hk
  refine (sum_le_sum (fun i hi => (charge a i ht).trans
    (le_of_eq (congrArg (fun x => a.w.r * vertexCost a x) (mem_filter.mp hi).2)))).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deg k hk)) (mul_nonneg hr (nn k))
variable {d K m r : ℕ} {p : ℕ → ℕ} {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)}
    (a : Calendar p d K (range r) m)
    (hg : Set.InjOn g ↑(range r))
    (pick : ∀ j (s : Ω n), Option (Geometry J s (a.block j).card))
    {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (hn : m ≤ n) (ready : a.available (g:= g) pick Y R)
def guarded (g : ℕ → Fin n) (j : ℕ) (s : Ω n) :=
  if j < m ∧ s.1.val = j ∧ j < n ∧ Valid p g J (a.past j) s then pick j s else none
theorem sameGenerator :
    a.generator hg (guarded a pick g) = a.generator hg pick:= by
  funext j z
  unfold Calendar.generator guarded
  split <;> simp_all
include hn ready in
theorem guardReady : a.available (g:= g) (guarded a pick g) Y R:= by
  intro j hj z clk v good
  rw [guarded,if_pos ⟨hj,clk,by omega,v⟩]
  exact ready j hj z clk v good
theorem guardCost (C : ℝ)
    (h : ∀ j < m, ∀ s : Ω n, s.1.val = j → Valid p g J (a.past j) s → ¬bad Y R s →
      ∀ u, pick j s = some u →
      SEdg.pairs (a.block j).card * u.w.r ≤ 1/2 ∧ 2*u.w.r ≤ C/n) :
    ∀ j < m, ∀ s : Ω n, ¬bad Y R s → ∀ u, guarded a pick g j s = some u →
      SEdg.pairs (a.block j).card * u.w.r ≤ 1/2 ∧ 2*u.w.r ≤ C/n:= by
  intro j hj z good u sel
  unfold guarded at sel
  split at sel
  · rename_i b
    exact h j hj z b.2.1 b.2.2.2 good u sel
  contradiction
include hn ready in
theorem readStep {j : ℕ} (hj : j < m) (z : Ω n)
    (pos : 0 < (a.lawAt hg pick Y R j).p z) (good : ¬bad Y R z)
    (i : ℕ) (hi : 0 < i) (bd : i < (a.block j).card) (x y : Fin n) :
    ∃ w : Move pool z, a.generator hg pick j z = some w ∧ i < w.L ∧
      (∀ X Z : pool z, X.val = x → Z.val = y → y ∈ J x → Z ∈ w.w.N X) ∧
      SEdg.mass (a.kernel hg pick j z).p
        (fun t => t.2.2 (g (p (idx (a.block j) i))) = x ∧ t.2.2 (g (idx (a.block j) i)) = y) =
      SEdg.mass w.q.p (fun t => (SWlk.read w.v (w.o.par i) t).val = x ∧
        (SWlk.read w.v i t).val = y):= by
  obtain ⟨_,v,c⟩ := a.supported hg pick Y R hn ready _ hj.le z pos
  have clk:= c good
  rw [clk] at v
  obtain ⟨u,sel⟩ := ready _ hj z clk v good
  let b:= tile g _ (a.onBlock hg hj)
  let w:= a.insertMove j hj z (by omega) u hg
  have act:= a.actual hg pick hj hn clk v u sel
  refine ⟨w,act,bd,?_,?_⟩
  · intro X Z ex ez ad
    change Z ∈ u.w.N X
    rw [u.host,SHst.adj,ex,ez]
    exact ad
  have par:= (a.valid j hj).parent i hi bd
  have atK (k : ℕ) (hk : k < (a.block j).card) (t : Tape w.L (pool z)) :
      (w.next t).2.2 (g (idx (a.block j) k)) = (SWlk.read w.v k t).val:= by
    have hk' : k < w.L:= hk
    rw [SWlk.read,dif_pos hk']
    exact newLabel z b t ⟨k,hk⟩
  unfold Calendar.kernel
  rw [process,act,← par.2]
  change SEdg.mass w.step.p _ = _
  rw [mass_mean,Move.step,pushmean,mass_mean]
  unfold mean
  apply sum_congr rfl
  intro t _
  simp only [atK _ (par.1.trans bd),atK _ bd]
  congr 1
  split <;> split <;> first | rfl | contradiction
theorem mask {Z : Type} [Fintype Z] (L : ℕ → Z → Law Z) (T : I → Z → ℝ)
    (B : Z → ℝ) (z : Z) (A : Z → Prop) (P : Z → ℝ) (j : ℕ)
    (zero : ∀ s, 0 < (dist L T B z j).p s → ¬bad T B s → ¬ A s → P s = 0) :
    flux L T B z (fun _ => True) P j = flux L T B z A P j:= by
  have enter (D : Z → Prop) (u : Z) (d : D u) (ok : ¬bad T B u) : u ∈ StarPairs.alive T B D :=
    mem_filter.mpr ⟨mem_univ _,d,ok⟩
  unfold flux
  symm
  apply sum_subset
  · intro u h
    obtain ⟨b,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨enter (fun _ => True) u trivial (readAlive T B A u b).2.2,c⟩
  intro u h ne
  obtain ⟨b,c⟩ := mem_filter.mp h
  have good:= (readAlive T B (fun _ => True) u b).2.2
  have f : ¬A u:= fun hu => ne (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu,good⟩,c⟩)
  rw [zero u c good f,mul_zero]
theorem children {V U S : Finset ℕ} {root : ℕ} (b : Piece p U V root) (sub : V ⊆ S)
    (deg : ∀ i, (SCut.children p S i).card ≤ d) (i : ℕ) :
    (((range V.card).erase 0).filter fun j => b.order.par j = i).card ≤ d:= by
  let C:= ((range V.card).erase 0).filter fun j => b.order.par j = i
  have incl : C.image (idx V) ⊆ SCut.children p S (idx V i):= by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hj
    obtain ⟨ne,t⟩ := mem_erase.mp u
    have hi:= mem_range.mp t
    have w : i < j:= v ▸ b.order.prior j (by omega) hi
    refine mem_filter.mpr ⟨sub (idx_mem j hi),?_,(sorted (w.trans hi) hi).mpr w⟩
    change localPar p V j = i at v
    rw [← (b.parent j (by omega) hi).2,v]
  have z:= (card_le_card incl).trans (deg _)
  rw [card_image_of_injOn ((idx_inj V).mono (show (↑C : Set ℕ) ⊆ ↑(range V.card) from
    fun _ hj => (mem_erase.mp (mem_filter.mp hj).1).2))] at z
  exact z
theorem weightedTransfer {Z : Type} [Fintype Z] (q : Law Z) (S : Finset Z)
    (P E : Z → ℝ) (u v t b : ℝ) (hu : 0 ≤ u) (hv : v = t*u)
    (mass : |(∑ z ∈ S, q.p z) - t| ≤ b)
    (loc : ∀ z ∈ S, |P z - u| ≤ E z) :
    |(∑ z ∈ S, q.p z * P z) - v| ≤ (∑ z ∈ S, q.p z * E z) + b*u:= by
  subst v
  refine (abs_sub_le _ ((∑ z ∈ S, q.p z)*u) _).trans (add_le_add ?_ ?_)
  · rw [sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro z hz
    rw [← mul_sub,abs_mul,abs_of_nonneg (q.pos z)]
    exact mul_le_mul_of_nonneg_left (loc z hz) (q.pos z)
  rw [← sub_mul,abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_right mass hu
theorem weightedBlock {Z : Type} [Fintype Z] (q : Law Z) (S : Finset Z)
    (H : Finset ℕ) (P E : ℕ → Z → ℝ) (u v t b C : ℝ) (hu : 0 ≤ u)
    (hv : v = t*u) (hc : 0 ≤ C)
    (mass : |(∑ z ∈ S, q.p z) - t| ≤ b)
    (loc : ∀ i ∈ H, ∀ z ∈ S, |P i z - u| ≤ E i z)
    (bound : ∀ z ∈ S, ∑ i ∈ H, E i z ≤ C) :
    ∑ i ∈ H, |(∑ z ∈ S, q.p z * P i z) - v| ≤ C + H.card * (b*u):= by
  refine (sum_le_sum (fun i hi => weightedTransfer q S _ _ _ _ _ _ hu hv mass (loc i hi))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  refine add_le_add ?_ le_rfl
  have m : ∑ z ∈ S, q.p z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun z _ _ => q.pos z)).trans q.total.le
  refine le_trans ?_ (mul_le_of_le_one_left hc m)
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (bound z hz) (q.pos z)
theorem internalBudget (q : Law (Ω n)) (S : Finset (Ω n))
    (l d : ℕ) (P E : ℕ → Ω n → ℝ) (u v t b ρ B : ℝ) (hu : 0 ≤ u)
    (hv : v = t*u) (hr : 0 ≤ ρ) (hb : 0 ≤ B)
    (mass : |(∑ z ∈ S, q.p z) - t| ≤ b)
    (loc : ∀ i ∈ (range l).erase 0, ∀ z ∈ S, |P i z - u| ≤ E i z)
    (moves : ∀ z ∈ S, ∃ w : Move pool z, w.L = l ∧ 0 ≤ w.w.θ ∧ w.w.r ≤ ρ ∧
      w.w.bill w.o w.B ≤ B ∧
      (∀ k ∈ range w.L, (((range w.L).erase 0).filter fun i => w.o.par i = k).card ≤ d) ∧
      ∀ i ∈ (range l).erase 0, E i z ≤ arcCost w i) :
    ∑ i ∈ (range l).erase 0, |(∑ z ∈ S, q.p z * P i z) - v| ≤
      d * ρ * B + ((range l).erase 0).card * (b*u):= by
  apply weightedBlock q S _ P E u v t b _ hu hv (by positivity) mass loc
  intro z hz
  obtain ⟨w,rfl,ht,rw',bw,deg,dom⟩ := moves z hz
  have rp : 0 ≤ w.w.r:= (one_div_pos.mpr (mul_pos w.w.db w.w.pos)).le
  exact (sum_le_sum dom).trans ((chargeSum w ht d deg).trans
    ((mul_le_mul_of_nonneg_left bw (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rw' (by positivity)) hb)))
theorem numerical {l L : ℕ} {C ρ : ℝ} (hn' : 0 < (n : ℝ)) (hc : 0 ≤ C)
    (hl : l ≤ L) (size : 2*C*(L : ℝ)^2 ≤ n) (bound : ρ ≤ C/n) :
    SEdg.pairs l * ρ ≤ 1/2 ∧ 2*ρ ≤ 2*C/n:= by
  have hp : 0 ≤ SEdg.pairs l:= sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have ll : (l : ℝ) ≤ L:= by exact_mod_cast hl
  have pp : SEdg.pairs l ≤ (L : ℝ)^2:= by
    nlinarith [SEdg.pairs_eq l, Nat.cast_nonneg (α:= ℝ) l]
  constructor
  · refine ((mul_le_mul_of_nonneg_left bound hp).trans (mul_le_mul_of_nonneg_right pp (div_nonneg hc hn'.le))).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hn']
    linarith
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)
include hn ready in
theorem connector (i u : ↥(range r)) (early : a.timeOf u < a.timeOf i)
    (x y : Fin n) (D C : ℝ) (hd : 0 < D) (hn' : 0 < (n : ℝ)) (hc : 0 ≤ C)
    (size : 2*C*((1+d*K : ℕ) : ℝ)^2 ≤ n)
    (bound : ∀ j < m, ∀ z : Ω n, z.1.val = j → Valid p g J (a.past j) z → ¬bad Y R z →
      ∀ w, pick j z = some w → w.w.r ≤ C/n) :
    |SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g u.val) = x ∧ z.2.2 (g i.val) = y)
        - 1/(D*n^2)| ≤ max (2*C*(2*C)) (1/D) / (n : ℝ)^2:= by
  have cost:= guardCost a (g:= g) pick Y R (2*C) (fun j hj z clk v good w sel =>
    numerical hn' hc (a.high j hj) size (bound j hj z clk v good w sel))
  have res:= a.uniformConnector hg (guarded a pick g) Y R hn
    (guardReady a pick Y R hn ready) (2*C) cost i u early x y D hd hn' (by positivity)
  unfold Calendar.lawAt Calendar.kernel at res ⊢
  rw [sameGenerator] at res
  exact res
include hn ready in
theorem blockArc (j : ℕ) (hj : j < m) (x y : Fin n) (ne : x ≠ y) (adj : y ∈ J x)
    (M e : ℕ → ℝ) (sch : Schedule pool (a.generator hg pick) Y R (initial n) m M e)
    (D ρ B : ℝ) (hd : 0 < D) (hr : 0 ≤ ρ) (hb : 0 ≤ B)
    (deg : ∀ i, (SCut.children p (range r) i).card ≤ d)
    (cost : ∀ z : Ω n, ¬bad Y R z → ∀ w, a.generator hg pick j z = some w →
      w.w.D = D ∧ 0 ≤ w.w.θ ∧ w.w.r ≤ ρ ∧ w.w.bill w.o w.B ≤ B) :
    ∑ k ∈ (range (a.block j).card).erase 0,
      |SEdg.mass (a.lawAt hg pick Y R m).p
      (fun z => idx (a.block j) k ∈ a.shown g J z ∧
        z.2.2 (g (p (idx (a.block j) k))) = x ∧ z.2.2 (g (idx (a.block j) k)) = y)
        - 1/(D*M 0^2)| ≤ d * ρ * B + ((range (a.block j).card).erase 0).card *
      (((∑ t ∈ range j, e t) + SEdg.mass (a.lawAt hg pick Y R j).p (bad Y R)) *
        (1/(D*M j^2))):= by
  let P:= fun k z => SEdg.mass (a.kernel hg pick j z).p
    (fun t => t.2.2 (g (p (idx (a.block j) k))) = x ∧ t.2.2 (g (idx (a.block j) k)) = y)
  let A:= fun z : Ω n => x ∈ pool z ∧ y ∈ pool z
  let S:= aliveAt (a.kernel hg pick) Y R (initial n) A j
  let E:= fun k z => |P k z - 1/(D*M j^2)|
  have mj:= sch.pos j hj.le
  have mo:= sch.pos 0 (Nat.zero_le _)
  refine le_trans (b:= ∑ k ∈ (range (a.block j).card).erase 0,
      |flux (a.kernel hg pick) Y R (initial n) A (P k) j - 1/(D*M 0^2)|) ?_ ?_
  · apply sum_le_sum
    intro k hk
    have lt:= mem_range.mp (mem_erase.mp hk).2
    have kp:= Nat.pos_of_ne_zero (mem_erase.mp hk).1
    have mem:= idx_mem k lt
    let i : ↥(range r):= ⟨idx (a.block j) k,a.bound hj (a.enters hj mem)⟩
    have tm : a.timeOf i = j:= by
      have h:= (a.past_iff hj i).mp (a.enters hj mem)
      have f : ¬a.timeOf i < j:= fun h' =>
        disjoint_left.mp (a.valid j hj).dis ((a.past_iff hj.le i).mpr h') mem
      omega
    have par:= (a.valid j hj).parent k kp lt
    have pm : p i.val ∈ a.past (a.timeOf i+1):= by
      rw [tm]
      apply a.enters hj
      change p (idx (a.block j) k) ∈ _
      rw [← par.2]
      exact idx_mem _ (par.1.trans lt)
    have eq:= a.twoExposure hg pick Y R hn ready i _ pm x y
    rw [tm] at eq
    rw [eq,mask _ _ _ _ A (P k) j]
    intro z pos good no
    obtain ⟨w,_,_,_,q⟩ := readStep a hg pick Y R hn ready hj z pos good k kp lt x y
    unfold P
    rw [q,SEdg.mass]
    apply sum_eq_zero
    intro t _
    split
    · rename_i hit
      exact (no ⟨hit.1 ▸ (SWlk.read w.v (w.o.par k) t).property,
        hit.2 ▸ (SWlk.read w.v k t).property⟩).elim
    rfl
  refine internalBudget (a.lawAt hg pick Y R j) S _ d P E _ _ ((M j/M 0)^2) _ ρ B
    (by positivity) (by rw [div_pow]; field_simp) hr hb ?_ (fun _ _ _ _ => le_rfl) ?_
  · unfold S aliveAt Calendar.lawAt Cap08.dist
    rw [← StarBridge.supportSum]
    exact (sch.initialSegment _ hj.le).pair x y (mem_univ _) (mem_univ _) ne
  intro z hz
  obtain ⟨live,pos⟩ := mem_filter.mp hz
  obtain ⟨⟨hx,hy⟩,good⟩ := (readAlive Y R A z live).2
  obtain ⟨_,v,c⟩ := a.supported hg pick Y R hn ready j hj.le z pos
  have clk:= c good
  rw [clk] at v
  obtain ⟨u,sel⟩ := ready j hj z clk v good
  let w:= a.insertMove j hj z (by omega) u hg
  have act : a.generator hg pick j z = some w:= a.actual hg pick hj hn clk v u sel
  obtain ⟨den,ht,rw',bw⟩ := cost z good w act
  refine ⟨w,rfl,ht,rw',bw,fun k _ => children (a.valid j hj) (fun _ h => a.bound hj (a.enters hj h)) deg k,?_⟩
  intro k hk
  have lt:= mem_range.mp (mem_erase.mp hk).2
  have kp:= Nat.pos_of_ne_zero (mem_erase.mp hk).1
  obtain ⟨w',act',b,edge,eq⟩ := readStep a hg pick Y R hn ready hj z pos good k kp lt x y
  have ident:= Option.some.inj (act'.symm.trans act)
  subst w'
  obtain ⟨_,_,sz,_⟩ := sch.move j hj z good pos
  have h:= StarBudget.directed w.w w.o w.v w.ρ w.B w.start w.cap w.small
    (den.symm ▸ hd) ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Subtype.val e))
    (edge _ _ rfl rfl adj) k b kp
  unfold E P
  rw [eq,← sz,← den]
  simpa only [Subtype.ext_iff,Move.q,arcCost] using! h
end Cap10
end
open Finset SSt SRun SWlk SStop StarLocal Cap08 Cap09
open scoped Classical
noncomputable section
namespace Cap11
variable {n d K m r : ℕ} {p : ℕ → ℕ} (a : Calendar p d K (range r) m)
theorem historySum (h : ℕ → ℝ) (t : ℕ) (ht : t ≤ m) :
    ∑ i ∈ a.past t, h i = ∑ j ∈ range t, ∑ k ∈ range (a.block j).card,
      h (idx (a.block j) k):= by
  induction t with
  | zero => simp [a.start]
  | succ t ih =>
    rw [a.advance t ht,sum_union (a.valid t ht).dis,sum_range_succ,ih (by omega)]
    have im : (range (a.block t).card).image (idx (a.block t)) = a.block t:= by
      ext x
      constructor
      · intro e
        obtain ⟨k,hk,rfl⟩ := mem_image.mp e
        exact idx_mem _ (mem_range.mp hk)
      intro e
      exact mem_image.mpr ⟨_,mem_range.mpr (rank_mem e),undo e⟩
    rw [← sum_image (idx_inj _),im]
theorem reindex (h : ℕ → ℝ) :
    ∑ i ∈ (range r).erase 0, h i =
    (∑ j ∈ range m, ∑ k ∈ (range (a.block j).card).erase 0, h (idx (a.block j) k)) +
      ∑ j ∈ (range m).erase 0, h (a.root j):= by
  let H:= fun i => if i = 0 then (0:ℝ) else h i
  have er (s : Finset ℕ) (f : ℕ → ℝ) :
      ∑ i ∈ s.erase 0, f i = ∑ i ∈ s, if i = 0 then 0 else f i:= by
    have eq : s.erase 0 = s.filter (fun i => i ≠ 0):= by ext; simp [and_comm]
    rw [eq,sum_filter]
    simp only [ne_eq,ite_not]
  rw [er,er (range m)]
  change ∑ i ∈ range r, H i = _
  have u:= historySum a H m le_rfl
  rw [a.finish] at u
  rw [u,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have b:= a.valid j (mem_range.mp hj)
  have z:= mem_range.mpr (card_pos.mpr (show (a.block j).Nonempty from ⟨_,b.root⟩))
  rw [← sum_erase_add _ _ z]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
  · intro k hk
    have lt:= (sorted (mem_range.mp z) (mem_range.mp (mem_erase.mp hk).2)).mpr
      (Nat.pos_of_ne_zero (mem_erase.mp hk).1)
    exact if_neg (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt lt))
  simp only [H,b.first,a.first j (mem_range.mp hj)]
theorem separate {A : Type} (s : Finset A) (P Q : A → ℝ) (u θ v G H : ℝ)
    (norm : (s.card:ℝ)*(u+u) = θ-v) (hv : 0 ≤ v)
    (hp : ∑ i ∈ s, |P i-u| ≤ G) (hq : ∑ i ∈ s, |Q i-u| ≤ H) :
    |(∑ i ∈ s, (P i+Q i))-θ| ≤ G+H+v:= by
  have eq : (∑ i ∈ s, (P i+Q i))-θ =
      ((∑ i ∈ s, (P i-u))+(∑ i ∈ s, (Q i-u))) - v:= by
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  rw [eq]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sum_le_sum_abs _ _).trans hp) ((abs_sum_le_sum_abs _ _).trans hq)))
    (abs_of_nonneg hv).le)
theorem clock {j : ℕ} (hj : j < m) (nz : j ≠ 0) :
    ∃ i u : ↥(range r), i.val = a.root j ∧ u.val = p (a.root j) ∧ a.timeOf u < a.timeOf i:= by
  have b:= a.valid j hj
  have par:= (b.ext (mt (a.first j hj).mp nz)).1
  let i : ↥(range r):= ⟨_,a.bound hj (a.enters hj b.root)⟩
  let u : ↥(range r):= ⟨_,a.bound hj.le par⟩
  refine ⟨i,u,rfl,rfl,?_⟩
  have eq:= a.once (a.timed i).1 hj (a.timed i).2 b.root
  rw [eq]
  exact (a.past_iff hj.le u).mp par
def price (n : ℕ) (C D : ℝ) (U s M : ℕ → ℝ) :=
  (∑ j ∈ range m, (d*(C/n)*U j + ((range (a.block j).card).erase 0).card *
    (s j * (1/(D*M j^2))))) +
    ((range m).erase 0).card * (max (2*C*(2*C)) (1/D) / (n:ℝ)^2)
theorem edgeProb {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)}
    (hg : Set.InjOn g ↑(range r))
    (pick : ∀ j (s : Ω n), Option (Geometry J s (a.block j).card))
    {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (hn : m ≤ n) (ready : a.available (g:= g) pick Y R)
    (M e U : ℕ → ℝ) (sch : Schedule pool (a.generator hg pick) Y R (initial n) m M e)
    (start : M 0 = n) (F : Finset (Sym2 (Fin n))) (D C : ℝ)
    (density : D = F.card/((n:ℝ)*(n-1)/2)) (hd : 0 < D) (he : 0 < (F.card:ℝ))
    (hn' : 1 < (n:ℝ)) (hr : 0 < r) (hc : 0 ≤ C)
    (size : 2*C*((1+d*K : ℕ) : ℝ)^2 ≤ n)
    (host : ∀ x y, s(x,y) ∈ F → x ≠ y ∧ y ∈ J x ∧ x ∈ J y)
    (cl : ∀ z, a.shown g J z ⊆ range r ∧ Set.InjOn (z.2.2 ∘ g) ↑(a.shown g J z) ∧
      ∀ i ∈ a.shown g J z, i ≠ 0 → p i ∈ a.shown g J z ∧ p i < i)
    (deg : ∀ i, (SCut.children p (range r) i).card ≤ d)
    (ub : ∀ j < m, 0 ≤ U j)
    (bound : ∀ j < m, ∀ z : Ω n, z.1.val = j → Valid p g J (a.past j) z → ¬bad Y R z →
      ∀ w, pick j z = some w → w.w.r ≤ C/n)
    (cost : ∀ j < m, ∀ z : Ω n, ¬bad Y R z → ∀ w, a.generator hg pick j z = some w →
      w.w.D = D ∧ 0 ≤ w.w.θ ∧ w.w.r ≤ C/n ∧ w.w.bill w.o w.B ≤ U j) :
    let s0:= fun j => (∑ t ∈ range j, e t) +
      SEdg.mass (a.lawAt hg pick Y R j).p (bad Y R)
    let θ:= ((r-1:ℕ):ℝ)/F.card
    ∀ x y, s(x,y) ∈ F →
      |(draw (a.lawAt hg pick Y R m)).mean (Cap07.Draw.edge
        (fun z => roads p (z.2.2 ∘ g) (a.shown g J z)) x y) - θ| ≤
        2*price a n C D U s0 M + θ/n:= by
  intro s0 θ x y hxy
  obtain ⟨ne,xy,yx⟩ := host x y hxy
  let μ:= a.lawAt hg pick Y R m
  let f:= fun x y i => SEdg.mass μ.p (fun z =>
    Cap09.direction p (z.2.2 ∘ g) (a.shown g J z) x y i)
  have one (x y : Fin n) (ne : x ≠ y) (adj : y ∈ J x) :
      ∑ i ∈ (range r).erase 0, |f x y i - 1/(D*n^2)| ≤ price a n C D U s0 M:= by
    rw [reindex a]
    unfold price
    apply add_le_add
    · apply sum_le_sum
      intro j hj
      have h:= mem_range.mp hj
      have k:= Cap10.blockArc a hg pick Y R hn ready j h x y ne adj M e sch D (C/n)
        (U j) hd (by positivity) (ub j h) deg (cost j h)
      rw [start] at k
      exact k
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨i,u,hi,hu,early⟩ := clock a (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1
    have k:= Cap10.connector a hg pick Y R hn ready i u early x y D C hd
      (by linarith) hc size bound
    rw [hi,hu] at k
    exact k
  rw [edgeSum μ (fun z => z.2.2 ∘ g) (a.shown g J) (fun z _ => cl z) x y ne,two_mul]
  refine separate _ _ _ _ _ _ _ _ ?_ (by unfold θ; positivity) (one x y ne xy) (one y x ne.symm yx)
  rw [card_erase_of_mem (mem_range.mpr hr),card_range,density]
  unfold θ
  convert normalize ((r-1:ℕ):ℝ) F.card n hn' he using 1
  ring
include a in
theorem capacity (hr : 0 < r) :
    ((range m).erase 0).card * K < r:= by
  have vol:= a.volume m le_rfl
  rw [a.finish,card_range] at vol
  have hm : 0 < m:= by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at vol
    omega
  have z:= mem_range.mpr hm
  rw [← sum_erase_add _ _ z] at vol
  have b:= card_pos.mpr (show (a.block 0).Nonempty from ⟨_,(a.valid 0 hm).root⟩)
  have l : ∑ _j ∈ (range m).erase 0, K ≤ ∑ j ∈ (range m).erase 0, (a.block j).card :=
    sum_le_sum fun j hj => a.low j (mem_range.mp (mem_erase.mp hj).2)
      (Nat.pos_of_ne_zero (mem_erase.mp hj).1)
  rw [sum_const,smul_eq_mul] at l
  omega
theorem scale (C D β S θ : ℝ) (U s M : ℕ → ℝ)
    (hn : 0 < (n:ℝ)) (hk : 0 < (K:ℝ)) (hr : 0 < r) (half : 2*r ≤ n)
    (hb : 0 < β) (hd : β ≤ D) (hs : 0 ≤ S) (err : ∀ j < m, s j ≤ S)
    (room : ∀ j < m, (n:ℝ)/2 ≤ M j) :
    (n:ℝ)*(2*price a n C D U s M + θ/n) ≤
      2*d*C*(∑ j ∈ range m, U j) + 4*S/β + max (2*C*(2*C)) (1/β)/K + θ:= by
  have dp:= hb.trans_le hd
  have hn2:= pow_pos hn 2
  have hh : 2*(r:ℝ) ≤ n:= by exact_mod_cast half
  have cq : (((range m).erase 0).card:ℝ)*K ≤ r:= by exact_mod_cast (capacity a hr).le
  let A:= max (2*C*(2*C)) (1/β)
  have ha : 0 ≤ A:= le_max_of_le_right (by positivity)
  have h : price a n C D U s M ≤ d*(C/n)*(∑ j ∈ range m, U j) +
      ((n:ℝ)/2)*(S*(4/(β*n^2))) + ((n:ℝ)/(2*K))*(A/n^2):= by
    unfold price
    rw [sum_add_distrib,← mul_sum]
    apply add_le_add
    · apply add_le_add le_rfl
      have vol:= a.volume m le_rfl
      rw [a.finish,card_range] at vol
      have l : ∑ j ∈ range m, (((range (a.block j).card).erase 0).card:ℝ) ≤ (n:ℝ)/2:= by
        refine le_trans (b:= (r:ℝ)) ?_ (by linarith)
        refine le_trans (b:= ((∑ j ∈ range m, (a.block j).card : ℕ):ℝ)) ?_ (by rw [vol])
        rw [Nat.cast_sum]
        exact sum_le_sum fun j _ => Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans
          (card_range _).le)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ S*(4/(β*n^2))))
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h1:= room j (mem_range.mp hj)
      have mp : 0 < M j:= by linarith
      refine (mul_le_mul_of_nonneg_right (err j (mem_range.mp hj)) (by positivity :
        0 ≤ 1/(D*M j^2))).trans (mul_le_mul_of_nonneg_left ?_ hs)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hd (show (n:ℝ)^2 ≤ 4*M j^2 by nlinarith) hn2.le dp.le]
    · have q : (((range m).erase 0).card:ℝ) ≤ (n:ℝ)/(2*K):= by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have w : max (2*C*(2*C)) (1/D) ≤ A :=
        max_le_max le_rfl (one_div_le_one_div_of_le hb hd)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right w hn2.le)
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right q (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl) hn.le).trans ?_
  unfold A
  apply le_of_eq
  field_simp
theorem telescope (b U : ℕ → ℝ) (step : ∀ i < m, b (i+1) = b i + 3*U i) :
    3*(∑ j ∈ range m, U j) = b m - b 0:= by
  rw [mul_sum,← sum_range_sub b m]
  exact sum_congr rfl fun i hi => by rw [step i (mem_range.mp hi)]; ring
theorem envelope (b U F l : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (base : 0 ≤ b 0) (hf : ∀ i, 0 ≤ F i) (hl : ∀ i, 0 ≤ l i)
    (inc : ∀ i, b (i+1) = b i + 3*U i)
    (cost : ∀ i, U i ≤ F i + 2*C*l i*b i)
    (j : ℕ) (small : ∑ i ∈ range j, l i ≤ 1/2) :
    b j ≤ Real.exp (3*C)*(b 0 + 3*∑ i ∈ range j, F i):= by
  have h:= SStop.barrier b (fun i => 3*F i) (fun i => 6*C*l i) base
    (fun i => by have:= hf i; positivity) (fun i => by have:= hl i; positivity)
    (fun i => by rw [inc]; linarith [cost i]) j
  simp only [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (add_nonneg base (mul_nonneg (by norm_num) (sum_nonneg fun i _ => hf i))))
theorem sixth {ι : Type} [Fintype ι] (a u c : ℝ)
    (big : (Fintype.card ι:ℝ) * (2*(12*(m:ℝ))^3) ≤ a*(u/c)^6)
    (j : ℕ) (hj : j ≤ m) :
    (Fintype.card ι:ℝ) * (2*(12*(j:ℝ))^3) ≤ a*(u/c)^6:= by
  refine le_trans ?_ big
  gcongr
theorem prefixBudget {I : Type} [Fintype I]
    (M : ℕ → (s : Ω n) → Option (Move pool s)) (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
    (c u f : ℝ) (hc : 0 < c) (hu : 0 < u) (ha : f < 1)
    (fit : ∀ j < m, ∀ s, ¬bad Y R s → ∀ b, M j s = some b → ∀ i, Fits pool Y R b i c)
    (init : ∀ i, |Y i (initial n)| + u ≤ R (initial n))
    (big : Fintype.card I * (2*(12*(m:ℝ))^3) ≤ f*(u/c)^6)
    (e : ℕ → ℝ) (pos : ∀ i < m, 0 ≤ e i) (j : ℕ) (hj : j ≤ m) :
    (∑ t ∈ range j, e t) + SEdg.mass
      (Cap08.dist (process pool M) Y R (initial n) j).p (bad Y R) ≤
      (∑ t ∈ range m, e t) + f:= by
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun i hi _ => pos i (mem_range.mp hi))) ?_
  exact (blockLaw pool M Y R (initial n) c u f hc hu ha j
    (fun t ht => fit t (ht.trans_le hj)) init (sixth (ι:= I) f u c big j hj)).1
theorem bill {s : Ω n} (w : Move pool s) (ρ T ε H B : ℝ)
    (hr : w.w.r ≤ ρ) (ht : 0 ≤ T) (he : 0 ≤ ε) (hb : 0 ≤ B) (tol : w.w.θ ≤ T)
    (small : SEdg.pairs w.L*w.w.r ≤ 1/2)
    (sh : Finset ℕ) (num : (sh.card:ℝ) ≤ H)
    (mix : ∀ i ∈ range w.L, w.w.rel w.o w.B i ≤ ε + if i ∈ sh then B else 0) :
    w.w.bill w.o w.B ≤ 2*w.L*ρ^2*(w.L:ℝ)^2 + ρ*(w.L*(ε+2*T)+B*H):= by
  have rp : 0 < w.w.r:= one_div_pos.mpr (mul_pos w.w.db w.w.pos)
  have hp : 0 ≤ SEdg.pairs w.L:= sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hz : 0 ≤ ρ:= rp.le.trans hr
  have pp : SEdg.pairs w.L ≤ (w.L:ℝ)^2:= by
    nlinarith [SEdg.pairs_eq w.L,Nat.cast_nonneg (α:= ℝ) w.L]
  unfold Window.bill
  apply add_le_add
  · have q : w.w.r*(SEdg.pairs w.L*w.w.r)/(1-SEdg.pairs w.L*w.w.r) ≤
        2*ρ^2*(w.L:ℝ)^2:= by
      rw [div_le_iff₀ (by linarith)]
      calc
        _ = w.w.r^2 * SEdg.pairs w.L:= by ring
        _ ≤ ρ^2*(w.L:ℝ)^2:= by gcongr
        _ ≤ _:= by nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ ρ^2*(w.L:ℝ)^2 by positivity)]
    exact (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  · refine le_trans (b:= ∑ i ∈ range w.L,
      ((ε+2*T)+(if i ∈ sh then B else 0))*ρ) ?_ ?_
    · apply sum_le_sum
      intro i hi
      unfold Window.err
      refine mul_le_mul ?_ hr rp.le ?_
      · linarith [mix i hi]
      split <;> positivity
    rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← sum_filter,
      sum_const,nsmul_eq_mul,mul_comm ρ]
    have hh:= (Nat.cast_le (α:= ℝ)).mpr (card_le_card
      (show ((range w.L).filter fun i => i ∈ sh) ⊆ sh from fun i hi => (mem_filter.mp hi).2))
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (by nlinarith [mul_le_mul_of_nonneg_right (hh.trans num) hb])) hz
end Cap11
end
open Finset SSt SRun SWlk SStop StarLocal Cap08 Cap09
open scoped Classical
noncomputable section
namespace Cap12
variable {n d K m r : ℕ} {p : ℕ → ℕ} {s : Ω n}
theorem shortCount {D V S : Finset ℕ} {x : ℕ} (b : Piece p D V x) (sub : V ⊆ S)
    (deg : ∀ i, (SCut.children p S i).card ≤ d) (R : ℕ) :
    ((range V.card).filter fun i => b.order.depth i < R).card ≤ (d+1)^R:= by
  refine SCut.shallow (p:= b.order.par) (r:= 0) _ ?_ ?_ R
  · intro i hi hz
    have h:= Nat.pos_of_ne_zero hz
    have l:= mem_range.mp hi
    have q:= b.order.prior i h l
    exact ⟨mem_range.mpr (q.trans l),q,b.order.inc i h l⟩
  intro i
  refine (card_le_card ?_).trans (Cap10.children b sub deg i)
  intro j hj
  obtain ⟨u,v,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(Nat.zero_le i |>.trans_lt h).ne',u⟩,v⟩
theorem floorMix (x β κ : ℝ) (hx : 0 < x) (hb : 0 < β) (h : 2 ≤ κ*x) :
    κ*β/2 ≤ (⌊κ*x⌋₊ : ℝ)*β/x:= by
  rw [le_div_iff₀ hx]
  have a : κ*x/2 ≤ (⌊κ*x⌋₊ : ℝ):= by linarith [Nat.lt_floor_add_one (κ*x)]
  nlinarith [mul_le_mul_of_nonneg_right a hb.le]
theorem mix (w : Move pool s) (b γ ε : ℝ) (t : ℕ)
    (hb : w.B ≤ b) (hg : 0 ≤ γ) (hd : γ ≤ w.w.δ) (he : 0 ≤ ε)
    (ht : (1-γ)^t*b ≤ ε) (i : ℕ) (hi : i ∈ range w.L) :
    w.w.rel w.o w.B i ≤ ε + if i ∈ ((range w.L).filter fun k => w.o.depth k < 2*t)
        then b else 0:= by
  have h:= w.w.delta_le w.v
  have u:= sub_nonneg.mpr h
  unfold Window.rel
  split
  · exact (mul_le_of_le_one_left w.bpos (pow_le_one₀ u (by linarith))).trans
      (hb.trans (le_add_of_nonneg_left he))
  rename_i no
  have z : t ≤ w.o.depth i / 2:= by
    simp only [mem_filter,hi,true_and] at no
    omega
  rw [add_zero]
  refine le_trans ?_ ht
  refine mul_le_mul ?_ hb w.bpos (pow_nonneg (by linarith) _)
  exact (pow_le_pow_of_le_one u (by linarith) z).trans
    (pow_le_pow_left₀ u (by linarith) _)
theorem joint (w : Move pool s) (U ρ : ℝ) (cost : w.w.bill w.o w.B ≤ U)
    (cap : w.w.r ≤ ρ) (small : SEdg.pairs w.L*w.w.r ≤ 1/2) :
    Cap08.jointCost pool w ≤ 2*U + 2*(w.L:ℝ)^2*ρ^2:= by
  have b : w.w.β ≤ 1:= by
    apply le_of_mul_le_mul_right _ w.w.pos
    rw [one_mul]
    exact (w.w.deg w.v).trans (by exact_mod_cast card_le_univ _)
  have z : 1 / size (pool s) ≤ w.w.r :=
    one_div_le_one_div_of_le (mul_pos w.w.db w.w.pos)
      (mul_le_of_le_one_left w.w.pos.le b)
  have pos:= one_div_pos.mpr w.w.pos
  have a:= pos.trans_le z
  have h:= a.trans_le cap
  unfold Cap08.jointCost
  refine add_le_add (by linarith) (max_le ?_ ?_)
  · rw [div_le_iff₀ (by linarith)]
    have c : (w.L:ℝ)^2*w.w.r^2 ≤ (w.L:ℝ)^2*ρ^2:= by gcongr
    nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ (w.L:ℝ)^2*ρ^2 by positivity)]
  rw [mul_pow]
  have c : (w.L:ℝ)^2*(1/size (pool s))^2 ≤ (w.L:ℝ)^2*ρ^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le (z.trans cap) _) (by positivity)
  nlinarith [show 0 ≤ (w.L:ℝ)^2*ρ^2 by positivity]
structure Params (n d K : ℕ) where
  β : ℝ
  κ : ℝ
  ε : ℝ
  η : ℝ
  D : ℝ
  t : ℕ
  b : ℕ → ℝ
  db : 0 < β
  dk : 0 < κ
  de : 0 ≤ ε
  tol : ∀ j, 0 ≤ η+b j
  large : 2*(1+d*K) < n
  room : 2*(2/β)*((1+d*K:ℕ):ℝ)^2 ≤ n
  floor : 2 ≤ κ*((n:ℝ)/2)
  decay : (1-κ*β/2)^t*(1/β^2) ≤ ε
variable (a : Calendar p d K (range r) m) (P : Params n d K)
  {g : ℕ → Fin n} {J : Fin n → Finset (Fin n)} (hg : Set.InjOn g ↑(range r))
  (half : 2*r ≤ n) (deg : ∀ i, (SCut.children p (range r) i).card ≤ d)
def cut (j : ℕ):= ⌊P.κ*a.remaining n j⌋₊
def pick (J : Fin n → Finset (Fin n)) :=
  a.chooseAt J P.D P.β P.η P.b (cut a P)
def rate:= (2/P.β)/n
def limit (j : ℕ) :=
  let l : ℝ:= (a.block j).card
  2*l*(rate P)^2*l^2 + rate P*(l*(P.ε+2*(P.η+P.b j))+
    (1/P.β^2)*(((d+1)^(2*P.t):ℕ):ℝ))
def budget (j : ℕ):= 2*limit a P j + 2*((a.block j).card:ℝ)^2*(rate P)^2
include half in
theorem free (j : ℕ) (hj : j ≤ m) : (n:ℝ)/2 ≤ a.remaining n j:= by
  have h:= card_le_card (a.bound hj)
  rw [card_range] at h
  unfold Calendar.remaining
  have hh : 2*((a.past j).card:ℝ) ≤ n:= by exact_mod_cast (by omega : 2*(a.past j).card ≤ n)
  linarith
include half in
theorem rateBound (j : ℕ) (hj : j < m) :
    1/(P.β*a.remaining n j) ≤ rate P:= by
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  have h:= free a half j hj.le
  have hp : 0 < a.remaining n j:= by linarith
  have b:= P.db
  unfold rate
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h b.le]
include half hg in
theorem guard (j : ℕ) (hj : j < m) (v : Valid p g J (a.past j) s)
    (u : Geometry J s (a.block j).card) (sel : pick a P J j s = some u) :
    u.w.r ≤ rate P ∧ P.κ*P.β/2 ≤ u.w.δ:= by
  unfold pick Calendar.chooseAt at sel
  obtain ⟨_,_,be,k⟩ := selection sel
  have sub:= a.bound hj.le
  have h:= card_le_card sub
  rw [card_range] at h
  have room : size (pool s) = a.remaining n j:= by
    unfold size Calendar.remaining
    rw [Fintype.card_coe,v.room (hg.mono (fun _ hx => sub hx)),Nat.cast_sub (by omega)]
  have l:= free a half j hj.le
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  rw [Window.r,Window.δ,be,k,room]
  exact ⟨rateBound a P half j hj, floorMix _ _ _ (by linarith) P.db
    (P.floor.trans (mul_le_mul_of_nonneg_left l P.dk.le))⟩
include half deg in
theorem costs {j : ℕ} (hj : j < m) (w : Move pool s)
    (act : a.generator hg (pick a P J) j s = some w) :
    w.w.D = P.D ∧ 0 ≤ w.w.θ ∧ w.w.r ≤ rate P ∧
    w.w.bill w.o w.B ≤ limit a P j ∧ Cap08.jointCost pool w ≤ budget a P j ∧
    w.L = (a.block j).card ∧ size (pool s) = a.remaining n j ∧
    ∀ y, (w.next y).1.val = j+1:= by
  unfold Calendar.generator at act
  split at act
  · rename_i gu
    obtain ⟨_,clk,le,v⟩ := gu
    cases sel : pick a P J j s with
    | none => simp [sel] at act
    | some u =>
      rw [sel,Option.map_some] at act
      obtain rfl:= Option.some.inj act
      let w:= a.insertMove j hj s (by omega) u hg
      obtain ⟨cap,lo⟩ := guard a P hg half j hj v u sel
      unfold pick Calendar.chooseAt at sel
      obtain ⟨den,tol,be,_⟩ := selection sel
      have b:= P.db
      have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
      have sm:= (Cap10.numerical hn (by positivity) (a.high j hj) P.room cap).1
      have br : w.B ≤ 1/P.β^2:= by
        change (if outside g p (a.root j) = none then 0 else 1/u.w.β^2) ≤ _
        rw [be]
        split <;> first | exact le_rfl | positivity
      have mix' := mix w _ _ _ P.t br (by have:= P.dk; positivity) lo P.de P.decay
      have sh:= shortCount (a.valid j hj) (fun _ h => a.bound hj (a.enters hj h)) deg (2*P.t)
      have bill' : w.w.bill w.o w.B ≤ limit a P j :=
        Cap11.bill w _ _ P.ε _ _ cap (P.tol j) P.de (by positivity) tol.le sm _
          (Nat.cast_le.mpr sh) mix'
      refine ⟨den,tol.symm ▸ P.tol j,cap,bill',joint w _ _ bill' cap sm,rfl,?_,
        fun y => congrArg Nat.succ clk⟩
      have sub:= a.bound hj.le
      have h:= card_le_card sub
      rw [card_range] at h
      unfold size Calendar.remaining
      rw [Fintype.card_coe,v.room (hg.mono (fun _ hx => sub hx)),Nat.cast_sub (by omega)]
  contradiction
theorem nonneg (j : ℕ) : 0 ≤ limit a P j:= by
  have:= P.db
  have:= P.de
  have:= P.tol j
  unfold limit rate
  dsimp
  positivity
variable {I : Type} (Y : I → Ω n → ℝ) (R : Ω n → ℝ)
include half hg in
theorem ready (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (ref : Fin n ⊕ (Fin n × Fin n) → ℝ)
    (low : ∀ j < m, P.β ≤ P.D - (P.η+P.b j))
    (base : ∀ x, |ref (.inl x)-P.D| ≤ P.η)
    (code : ∀ j < m, ∀ x y, P.κ ≤ ref (.inr (x,y))-P.b j)
    (ok : ∀ j < m, ∀ z : Ω n, z.1.val = j → ¬bad Y R z →
      ∀ i, |SHst.frac (pool z) (SHst.test J i) - ref i| ≤ P.b j) :
    a.available (g:= g) (pick a P J) Y R:= by
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  refine a.canChoose hg (by simpa) P.large Y R sym ref _ _ _ _ _ P.db low base ?_ ok ?_
  · intro j hj x y
    have hp : 0 ≤ a.remaining n j:= by linarith [free a half j hj.le]
    exact (Nat.floor_le (mul_nonneg P.dk.le hp)).trans
      (mul_le_mul_of_nonneg_right (code j hj x y) hp)
  intro j hj
  have:= P.db
  exact lt_of_le_of_lt (Cap10.numerical hn (by positivity) (a.high j hj)
    P.room (rateBound a P half j hj)).1 (by norm_num)
include half deg in
theorem schedule (avail : a.available (g:= g) (pick a P J) Y R)
    (start : ¬bad Y R (initial n)) :
    Schedule pool (a.generator hg (pick a P J)) Y R (initial n) m
      (a.remaining n) (budget a P):= by
  have hn:= P.large
  refine a.probabilistic hg (pick a P J) Y R (by rw [card_range]; omega)
    avail start _ ?_ ?_
  · intro j _
    have:= nonneg a P j
    unfold budget
    positivity
  intro j hj z _ w act
  obtain ⟨_,_,_,b,q,_⟩ := costs a P hg half deg hj w act
  refine ⟨b.trans ?_,q⟩
  unfold budget
  linarith [nonneg a P j,show 0 ≤ 2*((a.block j).card:ℝ)^2*(rate P)^2 by positivity]
theorem sixthBound {ι : Type} [Fintype ι] (A σ f L : ℝ)
    (hn : 0 < (n:ℝ)) (hl : 0 < L)
    (card : (Fintype.card ι:ℝ) ≤ A*n^2) (steps : 2*m ≤ n)
    (big : 2*A*6^3*(3*L)^6 ≤ f*σ^6*n) :
    (Fintype.card ι:ℝ) * (2*(12*(m:ℝ))^3) ≤ f*(σ*n/(3*L))^6:= by
  have h : 12*(m:ℝ) ≤ 6*n:= by
    have e : 2*(m:ℝ) ≤ n:= by exact_mod_cast steps
    linarith
  have ca : 0 ≤ A*(n:ℝ)^2:= (Nat.cast_nonneg _).trans card
  refine le_trans (b:= A*(n:ℝ)^2 * (2*(6*(n:ℝ))^3)) (by gcongr) ?_
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right big (pow_pos hn 5).le]
def radius (z : Ω n):= (n:ℝ)*P.b z.1.val
def width (d K : ℕ) : ℝ:= 3*((1+d*K:ℕ):ℝ)
include half deg in
theorem localFit (step : ∀ j < m, P.b (j+1) = P.b j + 3*limit a P j)
    {j : ℕ} (hj : j < m) (w : Move pool s) (act : a.generator hg (pick a P J) j s = some w)
    (T : Finset (Fin n)) (l z : ℝ) (hl : l ≤ w.L) (hz : z ≤ n) (hp : 0 ≤ z) :
    l + z*w.noise ≤ width d K ∧
    ∀ y, (SHst.part (pool s) T).card*w.w.bill w.o w.B + z*w.toll ≤
      radius P (w.next y) - radius P s:= by
  obtain ⟨_,_,_,bill,_,len,sz,nxt⟩ := costs a P hg half deg hj w act
  have clk : s.1.val = j:= by
    unfold Calendar.generator at act
    split at act
    · exact ‹_ ∧ _ ∧ _ ∧ _›.2.1
    contradiction
  have rem : (n:ℝ)/2 ≤ size (pool s) - w.L:= by
    have e:= free a half (j+1) hj
    unfold Calendar.remaining at e
    rw [a.advance j hj,card_union_of_disjoint (a.valid j hj).dis,Nat.cast_add] at e
    rw [sz,len,Calendar.remaining]
    linarith
  have den:= sub_pos.mpr w.spare
  have high : (w.L:ℝ) ≤ ((1+d*K:ℕ):ℝ):= by rw [len]; exact_mod_cast a.high _ hj
  constructor
  · have h : z*w.noise ≤ 2*w.L:= by
      rw [Move.noise,← mul_div_assoc,div_le_iff₀ den]
      nlinarith [mul_le_mul_of_nonneg_right (show z ≤ 2*(size (pool s)-w.L) by linarith)
        (Nat.cast_nonneg (α:= ℝ) w.L)]
    unfold width
    linarith
  intro y
  have h:= nonneg a P j
  have uu : size (pool s) ≤ n:= by rw [sz,Calendar.remaining]; simp
  have c : ((SHst.part (pool s) T).card:ℝ) ≤ n:= by
    rw [SHst.count]
    exact Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin n).le)
  have q : z*w.toll ≤ 2*n*limit a P j:= by
    rw [Move.toll,← mul_div_assoc,div_le_iff₀ den]
    have u:= (mul_le_mul_of_nonneg_left bill w.w.pos.le).trans (mul_le_mul_of_nonneg_right uu h)
    refine (mul_le_mul_of_nonneg_left u hp).trans ?_
    have k:= mul_le_mul_of_nonneg_right (show z ≤ 2*(size (pool s)-w.L) by linarith)
      (mul_nonneg (Nat.cast_nonneg n) h)
    linarith
  have k:= (mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right c h)
  rw [radius,radius,nxt,clk,step j hj]
  linarith
abbrev Tests (n : ℕ) (I : Type):= (Fin n ⊕ (Fin n × Fin n)) ⊕ I
def ref (J : Fin n → Finset (Fin n)) (i : Fin n ⊕ (Fin n × Fin n)) :=
  SHst.frac univ (SHst.test J i)
def tests (g : ℕ → Fin n) (J : Fin n → Finset (Fin n)) (A : I → Finset ℕ)
    (T : I → Finset (Fin n)) (i : Tests n I) (z : Ω n) :=
  Sum.elim (fun k => (n:ℝ)*(SHst.frac (pool z) (SHst.test J k)-ref J k))
    (fun k => Cap09.score g (a.past z.1.val) (A k) (T k) z) i
variable (A : I → Finset ℕ) (T : I → Finset (Fin n))
include half deg in
theorem fits (step : ∀ j < m, P.b (j+1) = P.b j + 3*limit a P j)
    (small : ∀ i, (A i).card ≤ n)
    {j : ℕ} (hj : j < m) (w : Move pool s) (act : a.generator hg (pick a P J) j s = some w)
    (i : Tests n I) : Fits pool (tests a g J A T) (radius P) w i (width d K):= by
  rcases i with i|i
  · have k:= localFit a P hg half deg step hj w act (SHst.test J i) 0 n
      (Nat.cast_nonneg _) le_rfl (Nat.cast_nonneg _)
    exact fractionFits _ _ _ _ _ _ (ref J i) (fun _ => rfl) (by simpa using k.1) (fun y _ => k.2 y)
  refine a.fitsTest hg _ _ _ _ (A i) (T i) (fun _ => rfl) act _ ?_ ?_
  · refine (localFit a P hg half deg step hj w act (T i) _ _ ?_ ?_ ?_).1
    · rw [(costs a P hg half deg hj w act).2.2.2.2.2.1]
      exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_range _).le
    · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (small i))
    exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card inter_subset_right))
  intro y _
  exact (localFit a P hg half deg step hj w act (T i) 0 _ (Nat.cast_nonneg _)
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (small i)))
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card inter_subset_right)))).2 y
include half hg in
theorem available (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (low : ∀ j < m, P.β ≤ P.D - (P.η+P.b j))
    (base : ∀ x, |ref J (.inl x)-P.D| ≤ P.η)
    (code : ∀ j < m, ∀ x y, P.κ ≤ ref J (.inr (x,y))-P.b j) :
    a.available (g:= g) (pick a P J) (tests a g J A T) (radius P):= by
  refine ready a P hg half _ _ sym _ low base code ?_
  intro j hj z clk good i
  have h:= lt_of_not_ge (fun e => good ⟨Sum.inl i,e⟩)
  change |(n:ℝ)*(_-ref J i)| < (n:ℝ)*P.b z.1.val at h
  rw [clk,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (lt_of_mul_lt_mul_left h (Nat.cast_nonneg _)).le
theorem zero (i : Tests n I) : tests a g J A T i (initial n) = 0:= by
  cases i <;> simp [tests,ref,initial,SSt.pool,a.start,Cap09.score,SHst.frac]
include half deg in
theorem survival [Fintype I] (step : ∀ j < m, P.b (j+1) = P.b j + 3*limit a P j)
    (small : ∀ i, (A i).card ≤ n)
    (f Q : ℝ) (hf : f < 1) (hb : 0 < P.b 0)
    (num : (Fintype.card (Tests n I):ℝ) ≤ Q*n^2)
    (big : 2*Q*6^3*(width d K)^6 ≤ f*(P.b 0)^6*n)
    (j : ℕ) (hj : j ≤ m) :
    (∑ t ∈ range j, budget a P t) +
      SEdg.mass (a.lawAt hg (pick a P J) (tests a g J A T) (radius P) j).p
        (bad (tests a g J A T) (radius P)) ≤ (∑ t ∈ range m, budget a P t) + f:= by
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  have hl : 0 < (((1+d*K:ℕ)):ℝ):= by positivity
  have sm:= a.steps
  rw [card_range] at sm
  refine Cap11.prefixBudget _ _ _ (width d K) (P.b 0*n) f (by unfold width; positivity)
    (by positivity) hf (fun i hi _ _ w act => fits a P hg half deg A T step small hi w act)
    ?_ (sixthBound Q _ f _ hn hl num (by omega : 2*m ≤ n) big) _ ?_ j hj
  · intro i
    rw [zero,abs_zero,zero_add,radius]
    exact (mul_comm _ _).le
  intro k _
  have:= nonneg a P k
  unfold budget
  positivity
include half deg in
theorem edge [Fintype I] (step : ∀ j < m, P.b (j+1) = P.b j + 3*limit a P j)
    (small : ∀ i, (A i).card ≤ n)
    (f Q : ℝ) (hf : f < 1) (hf0 : 0 ≤ f) (hb : 0 < P.b 0)
    (num : (Fintype.card (Tests n I):ℝ) ≤ Q*n^2)
    (big : 2*Q*6^3*(width d K)^6 ≤ f*(P.b 0)^6*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (low : ∀ j < m, P.β ≤ P.D - (P.η+P.b j))
    (base : ∀ x, |ref J (.inl x)-P.D| ≤ P.η)
    (code : ∀ j < m, ∀ x y, P.κ ≤ ref J (.inr (x,y))-P.b j)
    (F : Finset (Sym2 (Fin n))) (density : P.D = F.card/((n:ℝ)*(n-1)/2))
    (hd : P.β ≤ P.D) (he : 0 < (F.card:ℝ)) (hr : 0 < r) (hk : 0 < (K:ℝ))
    (host : ∀ x y, s(x,y) ∈ F → x ≠ y ∧ y ∈ J x ∧ x ∈ J y)
    (cl : ∀ z, a.shown g J z ⊆ range r ∧ Set.InjOn (z.2.2 ∘ g) ↑(a.shown g J z) ∧
      ∀ i ∈ a.shown g J z, i ≠ 0 → p i ∈ a.shown g J z ∧ p i < i) :
    let θ:= ((r-1:ℕ):ℝ)/F.card
    let C:= 2/P.β
    let μ:= a.lawAt hg (pick a P J) (tests a g J A T) (radius P) m
    ∀ x y, s(x,y) ∈ F →
      (n:ℝ)*|(draw μ).mean (Cap07.Draw.edge
        (fun z => roads p (z.2.2 ∘ g) (a.shown g J z)) x y) - θ| ≤
      2*d*C*(∑ j ∈ range m, limit a P j) + 4*((∑ j ∈ range m, budget a P j)+f)/P.β +
        max (2*C*(2*C)) (1/P.β)/K + θ:= by
  intro θ C μ x y xy
  have hn : 1 < (n:ℝ):= by exact_mod_cast (by omega : 1 < n)
  have hn0 : 0 < (n:ℝ):= by linarith
  have b:= P.db
  have ok:= available a P hg half A T sym low base code
  have sch:= schedule a P hg half deg _ _ ok (by
    rintro ⟨i,h⟩
    rw [zero,abs_zero,radius] at h
    exact (not_lt_of_ge h) (mul_pos hn0 hb))
  have st:= a.steps
  rw [card_range] at st
  have prob:= Cap11.edgeProb a hg _ _ _ (by omega) ok _ _ (limit a P) sch
    (by simp [Calendar.remaining,a.start]) F _ (2/P.β) density (b.trans_le hd) he hn hr
    (by positivity) P.room host cl deg (fun j _ => nonneg a P j)
    (fun j hj _ _ v _ u sel => (guard a P hg half j hj v u sel).1)
    (fun j hj _ _ w act => by
      obtain ⟨q,h,k,l,_⟩ := costs a P hg half deg hj w act
      exact ⟨q,h,k,l⟩) x y xy
  refine (mul_le_mul_of_nonneg_left prob hn0.le).trans
    (Cap11.scale a _ _ _ _ _ _ _ _ hn0 hk hr half b hd ?_ ?_ ?_)
  · refine add_nonneg (sum_nonneg ?_) hf0
    intro j _
    have:= nonneg a P j
    unfold budget
    positivity
  · exact fun j hj => survival a P hg half deg A T step small f Q hf hb num big j hj.le
  exact fun j hj => free a half j hj.le
open SHst
theorem singleDrift (w : Move pool s) (T : Finset (Fin n)) :
    |mean w.step (fun z => frac (pool z) T - frac (pool s) T)| ≤
      (part (pool s) T).card*w.w.bill w.o w.B/(size (pool s)-w.L):= by
  rw [Move.step,pushmean]
  refine le_trans (le_of_eq (congrArg abs ?_))
    (w.w.block w.o w.v w.ρ w.cap w.small w.B w.bpos w.start w.spare (part (pool s) T)).1
  apply sum_congr rfl
  intro t _
  rcases (w.q.pos t).eq_or_lt with h|h
  · change w.q.p t * _ = w.q.p t * _
    rw [← h,zero_mul,zero_mul]
  simp only [w.free t h,SHst.update]
  rfl
theorem refined (a : Move pool s) (A : Finset ℕ) (hA : A ⊆ range a.L) (T : Finset (Fin n))
    (r : ℝ) (hr : 0 ≤ r) (Y : Ω n → ℝ)
    (update : ∀ t, 0 < a.q.p t →
      Y (a.next t)-Y s = countMark a A (part (pool s) T) t -
        A.card * frac (pool s) T + r*(frac (pool (a.next t)) T - frac (pool s) T)) :
    let g:= fun b => Y b-Y s
    |mean a.step g| ≤ (part (pool s) T).card*a.w.bill a.o a.B + r*((part (pool s) T).card*a.w.bill a.o a.B/(size (pool s)-a.L)):= by
  intro g
  let f:= fun b : Ω n => frac (pool b) T - frac (pool s) T
  let C:= part (pool s) T
  let k:= (A.card:ℝ)*frac (pool s) T
  have drift:= singleDrift a T
  have eq : mean a.step g = mean a.q (countMark a A C) - k + r*mean a.step f:= by
    rw [Move.step,pushmean,pushmean]
    conv_rhs => lhs; rhs; rw [← mean_const a.q k]
    simp only [mean,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases (a.q.pos t).eq_or_lt with e|e
    · simp [← e]
    dsimp only [g,k,f,C]
    rw [update t e]; ring
  rw [eq]
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · have h:= markMean a A hA C
      simpa only [k,SHst.frac,C,SHst.count,StarLocal.size,Fintype.card_coe] using h
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left drift hr
def obsMark (g : ℕ → Fin n) (S : Finset ℕ) (x : Fin n) (z : Ω n) :=
  Cap09.score g (a.past z.1.val) S {x} z
include half deg in
theorem markStep {j : ℕ} (hj : j < m) (w : Move pool s)
    (act : a.generator hg (pick a P J) j s = some w)
    (S : Finset ℕ) (sm : S.card ≤ r) (x : Fin n) :
    |mean w.step (fun z => obsMark a g S x z - obsMark a g S x s)| ≤ 2*limit a P j:= by
  obtain ⟨_,_,_,bill,_,len,sz,nxt⟩ := costs a P hg half deg hj w act
  let l:= (S.card:ℝ) - (a.past (j+1) ∩ S).card
  have lo : 0 ≤ l:= sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card inter_subset_right))
  have high : l ≤ size (pool s) - w.L:= by
    have e:= free a half (j+1) hj
    unfold Calendar.remaining at e
    rw [a.advance j hj,card_union_of_disjoint (a.valid j hj).dis,Nat.cast_add] at e
    rw [sz,len,Calendar.remaining]
    have q : 2*(S.card:ℝ) ≤ n:= by exact_mod_cast (by omega : 2*S.card ≤ n)
    linarith [show l ≤ (S.card:ℝ) from sub_le_self _ (Nat.cast_nonneg _)]
  have sub : positions (a.block j) S ⊆ range w.L:= by rw [len]; exact filter_subset _ _
  refine (refined w _ sub {x} l lo (obsMark a g S x) ?_).trans ?_
  · unfold Calendar.generator at act
    split at act
    · rename_i gu
      obtain ⟨_,clk,_,_⟩ := gu
      cases sel : pick a P J j s with
      | none => simp [sel] at act
      | some u =>
        rw [sel,Option.map_some] at act
        obtain rfl:= Option.some.inj act
        intro y _
        have un : a.past j ∪ a.block j ⊆ range r:= by rw [← a.advance j hj]; exact a.bound hj
        unfold obsMark l
        simp only [nxt y,clk,a.advance j hj]
        exact markedStep (a.valid j hj) (hg.mono (fun _ h => un h)) (a.onBlock hg hj)
          (by omega) u S {x} y
    contradiction
  have c : ((part (pool s) {x}).card:ℝ) ≤ 1:= by
    rw [SHst.count]
    rw [← Nat.cast_one (R:= ℝ)]
    exact Nat.cast_le.mpr ((card_le_card (@inter_subset_right _ SHst.freeEq _ _)).trans (card_singleton x).le)
  have pos:= nonneg a P j
  have k:= (mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg (part (pool s) {x}).card)).trans
    (mul_le_of_le_one_left pos c)
  have den:= sub_pos.mpr w.spare
  rw [two_mul]
  refine add_le_add k ?_
  rw [← mul_div_assoc,div_le_iff₀ den]
  exact (mul_le_mul_of_nonneg_left k lo).trans (by nlinarith [mul_le_mul_of_nonneg_right high pos])
include half deg in
theorem mark (avail : a.available (g:= g) (pick a P J) Y R)
    (S : Finset ℕ) (sm : S.card ≤ r) (x : Fin n) :
    let μ:= a.lawAt hg (pick a P J) Y R m
    |mean μ (fun z => obsMark a g S x z + S.card/(n:ℝ)) - S.card/(n:ℝ)| ≤
      2*∑ j ∈ range m, limit a P j:= by
  intro μ
  let L:= a.kernel hg (pick a P J)
  let F:= obsMark a g S x
  let Z:= fun j z => mean (L j z) (fun t => F t - F z)
  have init : F (initial n) = 0:= by simp [F,obsMark,initial,SSt.pool,a.start,Cap09.score,frac]
  have eq:= Cap08.terminal L Y R (initial n) (fun _ _ => True) Z F m
    (fun _ _ _ _ _ => by simp [Z])
  rw [init,sub_zero] at eq
  have goal : mean μ (fun z => obsMark a g S x z + S.card/(n:ℝ)) - S.card/(n:ℝ) =
      mean (Cap08.dist L Y R (initial n) m) F:= by
    change mean μ (fun z => F z + S.card/(n:ℝ)) - _ = mean μ F
    simp only [mean,mul_add,sum_add_distrib,← sum_mul,μ.total,one_mul,add_sub_cancel_right]
  rw [goal,eq,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have h:= mem_range.mp hj
  let S' := aliveAt L Y R (initial n) (fun _ => True) j
  let q:= a.lawAt hg (pick a P J) Y R j
  have mass : ∑ z ∈ S', q.p z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => q.pos z)).trans q.total.le
  have nn:= nonneg a P j
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity : 0 ≤ 2*limit a P j) mass)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z hz
  obtain ⟨live,pos⟩ := mem_filter.mp hz
  have good:= (readAlive Y R (fun _ => True) z live).2.2
  have st:= a.steps
  rw [card_range] at st
  have mn : m ≤ n:= by omega
  obtain ⟨_,v,c⟩ := a.supported hg _ Y R mn avail j h.le z pos
  have clk:= c good
  rw [clk] at v
  obtain ⟨u,sel⟩ := avail j h z clk v good
  have act:= a.actual hg _ h mn clk v u sel
  rw [abs_mul,abs_of_nonneg pos.le]
  apply mul_le_mul_of_nonneg_left _ pos.le
  unfold Z L Calendar.kernel
  rw [process,act]
  exact markStep a P hg half deg h _ act S sm x
include half hg in
theorem unit (S : Finset ℕ) (sm : S ⊆ range r) (x : Fin n) (z : Ω n)
    (ht : z.1.val ≤ m) (v : Valid p g J (a.past z.1.val) z) :
    obsMark a g S x z + S.card/(n:ℝ) ∈ Set.Icc (0:ℝ) 1:= by
  let D:= a.past z.1.val
  have sub : D ⊆ range r:= a.bound ht
  have sizeS:= card_le_card sm
  rw [card_range] at sizeS
  have h:= card_le_card sub
  rw [card_range] at h
  have room:= v.room (hg.mono (fun _ hx => sub hx))
  let C:= (D ∩ S).filter fun i => z.2.2 (g i) = x
  let l : ℝ:= (S.card:ℝ)-(D ∩ S).card
  have q : 0 ≤ l:= sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card inter_subset_right))
  have u : l ≤ (pool z).card:= by
    change (pool z).card = n - D.card at room
    rw [room,Nat.cast_sub (show D.card ≤ n by omega)]
    have w:= card_le_card (union_subset sub sm)
    have k:= card_union_add_card_inter D S
    rw [card_range] at w
    have o : (S.card:ℝ)+D.card ≤ (n:ℝ)+(D ∩ S).card:= by exact_mod_cast (by omega : S.card + D.card ≤ n + (D ∩ S).card)
    unfold l
    linarith
  have eq : obsMark a g S x z + S.card/(n:ℝ) = (C.card:ℝ)+l*frac (pool z) {x}:= by
    simp only [obsMark,Cap09.score,mem_singleton,card_singleton,Nat.cast_one,mul_one_div,
      sub_add_cancel,C,D,l,sum_boole]
  rw [eq]
  constructor
  · unfold frac
    positivity
  by_cases hx : x ∈ pool z
  · have emp : C = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨ii,e⟩ := mem_filter.mp hi
      rw [v.free] at hx
      exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨g i,mem_image_of_mem _ (mem_inter.mp ii).1,e⟩)
    rw [emp,card_empty,Nat.cast_zero,zero_add,frac,@inter_eq_right _ SHst.freeEq _ _ |>.mpr (singleton_subset_iff.mpr hx),
      card_singleton,Nat.cast_one,← mul_div_assoc,mul_one]
    exact (div_le_one (by exact_mod_cast card_pos.mpr ⟨_,hx⟩)).mpr u
  have one : C.card ≤ 1:= by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,ei⟩ := mem_filter.mp hi
    obtain ⟨jj,ej⟩ := mem_filter.mp hj
    have di:= (mem_inter.mp ii).1
    have dj:= (mem_inter.mp jj).1
    exact hg (sub di) (sub dj) (v.inj (mem_image_of_mem _ di) (mem_image_of_mem _ dj)
      (ei.trans ej.symm))
  have em : @Inter.inter (Finset (Fin n)) (@instInter (Fin n) SHst.freeEq) (pool z) {x} = ∅ := by ext y; simp; aesop
  simp [frac,em,one]
theorem twoPins (w : Move pool s) (i j : ℕ) (hi : i < w.L) (hj : j < w.L)
    (ne : i ≠ j) (x y : pool s) (xy : x ≠ y)
    (sm : SEdg.pairs w.L*w.w.r ≤ 1/2) :
    SEdg.mass w.q.p (fun t => SWlk.read w.v i t = x ∧ SWlk.read w.v j t = y)
      ≤ 2*w.w.r^2:= by
  have hr : 0 ≤ w.w.r:= (one_div_pos.mpr (mul_pos w.w.db w.w.pos)).le
  rw [Move.q,Window.sample,accepted_law]
  let q:= w.w.raw w.o w.v w.ρ
  have cap:= w.w.limit w.o w.v w.ρ w.cap
  have pay:= (abs_le.mp (SEdg.edge_after_rejection q.pos q.total hr cap
    w.small i j hi hj ne x y xy)).2
  have cost : w.w.r^2*(SEdg.pairs w.L*w.w.r)/(1-SEdg.pairs w.L*w.w.r) ≤ w.w.r^2:= by
    apply (div_le_iff₀ (sub_pos.mpr w.small)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [sm]) (sq_nonneg _)
  let f:= fun k => if k = i then x else y
  have sub : ({i,j} : Finset ℕ) ⊆ range w.L:= by simp [insert_subset_iff,hi,hj]
  have raw:= SEdg.fixed_bound q.pos q.total hr cap _ sub f
  have eq : SEdg.fixed (SWlk.read (L:= w.L) w.v) {i,j} f =
      fun t => SWlk.read w.v i t = x ∧ SWlk.read w.v j t = y:= by
    funext t
    simp [SEdg.fixed,SEdg.pin,f,ne.symm]
  rw [eq] at raw
  simp only [card_insert_of_notMem (show i ∉ ({j}:Finset ℕ) by simp [ne]),card_singleton] at raw
  exact (sub_le_iff_le_add.mp pay).trans ((add_le_add cost raw).trans (two_mul _).ge)
def pairCost:= (max (2*(2/P.β)*(2*(2/P.β))) 1 + 1) / (n:ℝ)^2
include half in
theorem ordered (avail : a.available (g:= g) (pick a P J) Y R)
    (i u : ↥(range r)) (neq : i.val ≠ u.val) (early : a.timeOf u ≤ a.timeOf i)
    (x y : Fin n) (xy : x ≠ y) :
    SEdg.mass (a.lawAt hg (pick a P J) Y R m).p
      (fun z => i.val ∈ a.shown g J z ∧ z.2.2 (g u.val) = x ∧ z.2.2 (g i.val) = y)
      ≤ pairCost P:= by
  have st:= a.steps
  rw [card_range] at st
  have mn : m ≤ n:= by omega
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  have b:= P.db
  unfold pairCost
  rcases early.eq_or_lt with eq|lt
  case inr =>
    have z:= Cap10.connector a hg _ Y R mn avail i u lt x y 1 (2/P.β) one_pos hn
      (by positivity) P.room (fun j hj _ _ v _ w sel => (guard a P hg half j hj v w sel).1)
    rw [one_mul,div_one] at z
    rw [add_div]
    exact sub_le_iff_le_add.mp (abs_le.mp z).2
  obtain ⟨hj,mi⟩ := a.timed i
  have mu:= (a.timed u).2
  rw [eq] at mu
  rw [a.twoExposure hg _ Y R mn avail i _ (a.enters hj mu) x y]
  let S:= aliveAt (a.kernel hg (pick a P J)) Y R (initial n) (fun _ => True) (a.timeOf i)
  let q:= a.lawAt hg (pick a P J) Y R (a.timeOf i)
  have mass : ∑ z ∈ S, q.p z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => q.pos z)).trans q.total.le
  have nn : 0 ≤ pairCost P:= by unfold pairCost; positivity
  refine le_trans ?_ (mul_le_of_le_one_left nn mass)
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  obtain ⟨live,pos⟩ := mem_filter.mp hz
  have good:= (readAlive Y R (fun _ => True) z live).2.2
  apply mul_le_mul_of_nonneg_left _ pos.le
  obtain ⟨_,v,c⟩ := a.supported hg _ Y R mn avail _ hj.le z pos
  have clk:= c good
  rw [clk] at v
  obtain ⟨w,sel⟩ := avail _ hj z clk v good
  have cap:= guard a P hg half _ hj v w sel
  have sm:= (Cap10.numerical hn (by positivity) (a.high _ hj) P.room cap.1).1
  let l:= tile g _ (a.onBlock hg hj)
  let W:= a.insertMove _ hj z (by omega) w hg
  have ix (k : ℕ) (h : k ∈ a.block (a.timeOf i)) :
      ∃ t : Fin W.L, l t = g k:= by
    exact mem_image.mp (show g k ∈ univ.image l from by
      rw [show univ.image l = _ from tileImage (a.onBlock hg hj)]
      exact mem_image_of_mem _ h) |>.imp fun _ h => h.2
  obtain ⟨k,ek⟩ := ix _ mu
  obtain ⟨j,ej⟩ := ix _ mi
  have ne : k.val ≠ j.val:= fun e =>
    neq (hg i.property u.property (ej.symm.trans ((congrArg l (Fin.ext e.symm)).trans ek)))
  unfold Calendar.kernel
  dsimp only
  rw [process,a.actual hg (pick a P J) hj mn clk v w sel]
  change SEdg.mass W.step.p _ ≤ _
  rw [mass_mean,Move.step,pushmean,← mass_mean]
  have k1 (t : Tape W.L (pool z)) : (W.next t).2.2 (g u.val) = (t k).val :=
    (congrArg (place z l t) ek.symm).trans (newLabel z l t k)
  have j1 (t : Tape W.L (pool z)) : (W.next t).2.2 (g i.val) = (t j).val :=
    (congrArg (place z l t) ej.symm).trans (newLabel z l t j)
  by_cases both : x ∈ pool z ∧ y ∈ pool z
  · have bound:= twoPins W k.val j.val k.isLt j.isLt ne ⟨x,both.1⟩ ⟨y,both.2⟩
      (fun e => xy (congrArg Subtype.val e)) sm
    simp only [SWlk.read,dif_pos k.isLt,dif_pos j.isLt,Subtype.ext_iff] at bound
    simp only [k1,j1]
    refine bound.trans ?_
    have hp : 0 < W.w.r:= one_div_pos.mpr (mul_pos W.w.db W.w.pos)
    have hq : W.w.r ≤ (2/P.β)/n:= cap.1
    refine le_trans (b:= 2*((2/P.β)/n)^2) (by gcongr) ?_
    rw [div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [le_max_left (2*(2/P.β)*(2*(2/P.β))) (1:ℝ)]
  refine le_trans (le_of_eq ?_) nn
  apply sum_eq_zero
  intro t _
  split
  · rename_i hit
    rw [k1,j1] at hit
    exact (both ⟨hit.1 ▸ (t k).property,hit.2 ▸ (t j).property⟩).elim
  rfl
def nbr (p : ℕ → ℕ) (r k : ℕ):= insert (p k) (SCut.children p (range r) k)
theorem liftHit (v : ℕ → Fin n) (D : Finset ℕ) (sub : D ⊆ range r)
    (cl : ∀ i ∈ D, i ≠ 0 → p i ∈ D ∧ p i < i) (x z : Fin n)
    (h : z ∈ Cap04.near (roads p v D) x) :
    ∃ k ∈ D, v k = z ∧ ∃ i ∈ nbr p r k, i ∈ D ∧ v i = x:= by
  obtain ⟨i,hi,e⟩ := mem_image.mp (Cap04.near_iff.mp h)
  obtain ⟨nz,di⟩ := mem_erase.mp hi
  obtain ⟨dp,lt⟩ := cl i di nz
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨i,di,b,p i,mem_insert_self ..,dp,a⟩
  exact ⟨p i,dp,a,i,mem_insert_of_mem (mem_filter.mpr ⟨sub di,rfl,lt⟩),di,b⟩
theorem commonBound (v : ℕ → Fin n) (D : Finset ℕ) (sub : D ⊆ range r)
    (inj : Set.InjOn v ↑D) (cl : ∀ i ∈ D, i ≠ 0 → p i ∈ D ∧ p i < i)
    (x y : Fin n) :
    Cap07.Draw.common (roads p v D) x y ≤
      ∑ k ∈ range r, ∑ i ∈ nbr p r k, ∑ j ∈ nbr p r k,
        if i ∈ D ∧ j ∈ D ∧ v i = x ∧ v j = y then (1:ℝ) else 0:= by
  let H:= fun k => (∃ i ∈ nbr p r k, i ∈ D ∧ v i = x) ∧
    (∃ j ∈ nbr p r k, j ∈ D ∧ v j = y)
  let S:= (range r).filter H
  have l : Cap04.near (roads p v D) x ∩ Cap04.near (roads p v D) y ⊆ S.image v:= by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    obtain ⟨k,hk,ek,u⟩ := liftHit v D sub cl x z hx
    obtain ⟨t,ht,et,w⟩ := liftHit v D sub cl y z hy
    have:= inj hk ht (ek.trans et.symm)
    subst t
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨sub hk,u,w⟩,ek⟩
  unfold Cap07.Draw.common
  refine le_trans (Nat.cast_le.mpr ((card_le_card l).trans card_image_le)) ?_
  rw [show (S.card:ℝ) = ∑ k ∈ range r, if H k then (1:ℝ) else 0 by rw [← sum_filter]; simp [S]]
  apply sum_le_sum
  intro k _
  split
  · rename_i h
    obtain ⟨⟨i,hi,di,ei⟩,j,hj,dj,ej⟩ := h
    refine le_trans ?_ (single_le_sum (f:= fun i => ∑ j ∈ nbr p r k,
      if i ∈ D ∧ j ∈ D ∧ v i = x ∧ v j = y then (1:ℝ) else 0)
      (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) hi)
    refine le_trans ?_ (single_le_sum (f:= fun j =>
      if i ∈ D ∧ j ∈ D ∧ v i = x ∧ v j = y then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hj)
    simp [di,dj,ei,ej]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
theorem sumCap (q : Law (Ω n)) (S : Finset ℕ) (u : ℝ) (f : ℕ → Ω n → ℝ)
    (h : ∀ i ∈ S, mean q (f i) ≤ u) :
    mean q (fun z => ∑ i ∈ S, f i z) ≤ S.card*u:= by
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]
  simpa [mean] using sum_le_sum h
include half deg in
theorem commonMean (avail : a.available (g:= g) (pick a P J) Y R)
    (cl : ∀ z, a.shown g J z ⊆ range r ∧ Set.InjOn (z.2.2 ∘ g) ↑(a.shown g J z) ∧
      ∀ i ∈ a.shown g J z, i ≠ 0 → p i ∈ a.shown g J z ∧ p i < i)
    (x y : Fin n) (xy : x ≠ y) :
    let q:= a.lawAt hg (pick a P J) Y R m
    (draw q).mean (fun z => Cap07.Draw.common (roads p (z.2.2 ∘ g) (a.shown g J z)) x y)
      ≤ r*((d+1:ℝ)*((d+1:ℝ)*pairCost P)):= by
  intro q
  let H:= fun i j (z : Ω n) => i ∈ a.shown g J z ∧ j ∈ a.shown g J z ∧
      z.2.2 (g i) = x ∧ z.2.2 (g j) = y
  let f:= fun i j (z : Ω n) => if H i j z then (1:ℝ) else 0
  have nn : 0 ≤ pairCost P:= by unfold pairCost; positivity
  have bound (k : ℕ) : ((nbr p r k).card:ℝ) ≤ d+1:= by
    exact_mod_cast (card_insert_le (p k) (SCut.children p (range r) k)).trans
      (Nat.add_le_add_right (deg k) 1)
  refine le_trans (b:= mean q (fun z => ∑ k ∈ range r, ∑ i ∈ nbr p r k,
    ∑ j ∈ nbr p r k, f i j z)) ((draw q).mono fun z _ =>
      commonBound _ _ (cl z).1 (cl z).2.1 (cl z).2.2 x y) ?_
  refine le_trans (sumCap q (range r) ((d+1:ℝ)*((d+1:ℝ)*pairCost P))
    (fun k z => ∑ i ∈ nbr p r k, ∑ j ∈ nbr p r k, f i j z) ?_) (by rw [card_range])
  intro k _
  refine le_trans (sumCap q (nbr p r k) ((d+1:ℝ)*pairCost P)
    (fun i z => ∑ j ∈ nbr p r k, f i j z) ?_) (mul_le_mul_of_nonneg_right (bound k) (by positivity))
  intro i _
  refine le_trans (sumCap q (nbr p r k) (pairCost P) (f i) ?_)
    (mul_le_mul_of_nonneg_right (bound k) nn)
  intro j _
  rw [show mean q (f i j) = SEdg.mass q.p (H i j) by simp [mean,f,SEdg.mass,mul_ite]; apply sum_congr rfl; intro z _; by_cases h : H i j z <;> simp [h]]
  by_cases h : ∃ z, H i j z
  · obtain ⟨z,u,v,e,l⟩ := h
    have ne : i ≠ j:= by rintro rfl; exact xy (e.symm.trans l)
    let b : ↥(range r):= ⟨i,(cl z).1 u⟩
    let c : ↥(range r):= ⟨j,(cl z).1 v⟩
    rcases le_total (a.timeOf b) (a.timeOf c) with t|t
    · exact (SEdg.mono q.pos (fun _ w => ⟨w.2.1,w.2.2⟩)).trans
        (ordered a P hg half Y R avail c b ne.symm t x y xy)
    exact (SEdg.mono q.pos (fun _ w => ⟨w.1,w.2.2.2,w.2.2.1⟩)).trans
      (ordered a P hg half Y R avail b c ne t y x xy.symm)
  push Not at h
  simpa [SEdg.mass,h] using nn
def loadAt (g : ℕ → Fin n) (J : Fin n → Finset (Fin n)) (S : Finset ℕ)
    (x : Fin n) (z : Ω n) :=
  if z.1.val ≤ m ∧ Valid p g J (a.past z.1.val) z then
    obsMark a g S x z + S.card/(n:ℝ) else 0
include half deg in
theorem loadMean (avail : a.available (g:= g) (pick a P J) Y R)
    (S : Finset ℕ) (sm : S ⊆ range r) (x : Fin n) :
    let μ:= a.lawAt hg (pick a P J) Y R m
    (∀ z, loadAt a g J S x z ∈ Set.Icc (0:ℝ) 1) ∧
    |mean μ (loadAt a g J S x) - S.card/(n:ℝ)| ≤
      2*∑ j ∈ range m, limit a P j:= by
  intro μ
  constructor
  · intro z
    unfold loadAt
    split
    · rename_i h
      exact unit a hg half S sm x z h.1 h.2
    exact ⟨le_rfl,zero_le_one⟩
  have st:= a.steps
  rw [card_range] at st
  have mn : m ≤ n:= by omega
  have eq : mean μ (loadAt a g J S x) =
      mean μ (fun z => obsMark a g S x z + S.card/(n:ℝ)):= by
    apply sum_congr rfl
    intro z _
    rcases (μ.pos z).eq_or_lt with e|e
    · simp [← e]
    obtain ⟨h,v,_⟩ := a.supported hg _ Y R mn avail m le_rfl z e
    rw [loadAt,if_pos ⟨h,v⟩]
  rw [eq]
  exact mark a P hg half deg Y R avail S (by simpa using card_le_card sm) x
def slope:= 2*((1+d*K:ℕ):ℝ)^2*(rate P)^2 + rate P*(P.ε+2*P.η)
def fixed:= rate P*(1/P.β^2)*(((d+1)^(2*P.t):ℕ):ℝ)
theorem windowBound (half : 2*r ≤ n) (eta : 0 ≤ P.η) (base : 0 ≤ P.b 0)
    (step : ∀ i, P.b (i+1) = P.b i + 3*limit a P i) (j : ℕ) (hj : j ≤ m) :
    P.b j ≤ Real.exp (3*(2/P.β))*(P.b 0 + 3*(slope P*r + m*fixed P)):= by
  let l:= fun i => ((a.block i).card:ℝ)
  let F:= fun i => 2*l i*(rate P)^2*l i^2 + rate P*(l i*(P.ε+2*P.η)) + fixed P
  have b:= P.db
  have e:= P.de
  have sr : 0 ≤ rate P:= by unfold rate; positivity
  have sf : 0 ≤ fixed P:= by unfold fixed; positivity
  have sl : 0 ≤ slope P:= by unfold slope; positivity
  have vl : ∑ i ∈ range j, l i ≤ r:= by
    have h:= (a.volume j hj).le.trans (card_le_card (a.bound hj))
    rw [card_range] at h
    unfold l
    exact_mod_cast h
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  refine (Cap11.envelope P.b (limit a P) F (fun i => l i/n) (2/P.β)
    (by positivity) base (fun i => by unfold F l; positivity)
    (fun i => by unfold l; positivity) step (fun i => ?_) j ?_).trans ?_
  · unfold limit F l fixed rate
    dsimp
    exact le_of_eq (by ring)
  · rw [← sum_div,div_le_iff₀ hn]
    have h : 2*(r:ℝ) ≤ n:= by exact_mod_cast half
    linarith
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ i ∈ range j, (slope P*l i + fixed P):= by
      apply sum_le_sum
      intro i hi
      have h : l i ≤ ((1+d*K:ℕ):ℝ):= by
        unfold l
        exact_mod_cast a.high i ((mem_range.mp hi).trans_le hj)
      have l0 : 0 ≤ l i:= by unfold l; positivity
      unfold F slope
      have z:= mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 h 2)
        (by positivity : 0 ≤ 2*l i*(rate P)^2)
      linarith
    _ ≤ _:= by
      rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left vl sl)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) sf)
end Cap12
end
open Finset SSt SRun SWlk SStop StarLocal Cap08 Cap09 Cap12
open scoped Classical
noncomputable section
namespace Cap13
variable {n d K m r k : ℕ} {p : ℕ → ℕ}
theorem reference (F : Finset (Sym2 (Fin n))) (D : ℝ)
    (density : D = F.card/((n:ℝ)*(n-1)/2)) (he : 0 < (F.card:ℝ))
    (large : 2 ≤ D*(n-1)) (hn : 3 ≤ (n:ℝ)) (hd : 3 ≤ (d:ℝ))
    (half : 2*r ≤ n) (upper : ∀ i, ((Cap04.near F i).card:ℝ) ≤ 2*D*n) :
    let θ:= ((r-1:ℕ):ℝ)/F.card
    θ ∈ Set.Icc (0:ℝ) (1/2) ∧
    ∀ i j, |(if i = j then θ else 2*θ)*Cap07.Draw.common F i j| ≤ 2*d:= by
  intro θ
  have hn0 : 0 < (n:ℝ):= by linarith
  have e : D*((n:ℝ)*(n-1)/2) = F.card :=
    (eq_div_iff (by
      have : 0 < (n:ℝ)-1:= by linarith
      positivity)).mp density
  have q : 2*((r-1:ℕ):ℝ) ≤ n:= by exact_mod_cast (by omega : 2*(r-1) ≤ n)
  have ht : 0 ≤ θ:= by unfold θ; positivity
  have t : θ*(D*(n-1)) ≤ 1:= by
    apply le_of_mul_le_mul_right _ hn0
    rw [one_mul,show θ*(D*(n-1))*n = 2*θ*F.card by rw [← e]; ring]
    unfold θ
    rw [mul_assoc,div_mul_cancel₀ _ he.ne']
    exact q
  refine ⟨⟨ht,by nlinarith⟩,?_⟩
  intro i j
  have u : Cap07.Draw.common F i j ≤ 2*D*n :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (upper i)
  have v : 0 ≤ Cap07.Draw.common F i j:= Nat.cast_nonneg _
  have w : 2*θ*(2*D*n) ≤ 2*d:= by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)-1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right t hn0.le, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hn)]
  split <;> rw [abs_of_nonneg (by positivity)] <;>
    exact (mul_le_mul (by linarith) u v (by positivity)).trans w
variable (a : Calendar p d K (range r) m) (P : Params n d K)
  {J : Fin n → Finset (Fin n)} {I : Type} (A : I → Finset ℕ) (T : I → Finset (Fin n))
set_option maxHeartbeats 1600000 in
theorem insertion [Fintype I] {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
    {v : ℕ → Fin k} (le : k ≤ n) (l : Listing G B r v p) (dg : G.maxDegree ≤ d)
    (dt : 3 ≤ (d:ℝ)) (half : 2*r ≤ n) (step : ∀ j < m, P.b (j+1) = P.b j + 3*limit a P j)
    (small : ∀ i, (A i).card ≤ n)
    (f Q : ℝ) (hf : f < 1) (hf0 : 0 ≤ f) (hb : 0 < P.b 0)
    (num : (Fintype.card (Tests n I):ℝ) ≤ Q*n^2)
    (big : 2*Q*6^3*(width d K)^6 ≤ f*(P.b 0)^6*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (low : ∀ j < m, P.β ≤ P.D - (P.η+P.b j))
    (base : ∀ x, |ref J (.inl x)-P.D| ≤ P.η)
    (code : ∀ j < m, ∀ x y, P.κ ≤ ref J (.inr (x,y))-P.b j)
    (F : Finset (Sym2 (Fin n))) (density : P.D = F.card/((n:ℝ)*(n-1)/2))
    (hd : P.β ≤ P.D) (he : 0 < (F.card:ℝ)) (hr : 0 < r) (hk : 0 < (K:ℝ))
    (host : ∀ x y, s(x,y) ∈ F → x ≠ y ∧ y ∈ J x ∧ x ∈ J y)
    (back : ∀ x y, y ∈ J x → s(x,y) ∈ F)
    (large : 2 ≤ P.D*(n-1)) (upper : ∀ i, ((Cap04.near F i).card:ℝ) ≤ 2*P.D*n)
    (S : Bool → Finset ℕ) (sub : ∀ b, S b ⊆ range r) :
    let θ:= ((r-1:ℕ):ℝ)/F.card
    let C:= 2/P.β
    let U:= ∑ j ∈ range m, limit a P j
    let E:= ∑ j ∈ range m, budget a P j
    let g:= labels le v
    let Y:= tests a g J A T
    let μ:= a.lawAt (l.labelsInj le) (pick a P J) Y (radius P) m
    Data μ F (fun z => roads p (z.2.2 ∘ g) (a.shown g J z))
      (fun z b x => loadAt a g J (S b) x z) (fun b => (S b).card/(n:ℝ)) d θ
      ((2*d*C*U + 4*(E+f)/P.β + max (2*C*(2*C)) (1/P.β)/K + θ)/n)
      (max (2*U) (r*((d+1:ℝ)*((d+1:ℝ)*pairCost P)))) f (bad Y (radius P)):= by
  intro θ C U E g Y μ
  have hn : 3 ≤ (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 3 ≤ n)
  have h : 0 < (n:ℝ):= by linarith
  have hg:= l.labelsInj le
  have deg:= l.degree dg
  have cl:= a.readable (J:= J) hg l
  have av:= available a P hg half A T sym low base code
  have refD:= reference F P.D density he large hn dt half upper
  have law:= fun b x => loadMean a P hg half deg Y (radius P) av (S b) (sub b) x
  have nn : 0 ≤ U:= sum_nonneg fun i _ => nonneg a P i
  have ne : 0 ≤ E:= by
    apply sum_nonneg
    intro i _
    have:= nonneg a P i
    unfold Cap12.budget
    positivity
  refine ⟨fun z => (a.legalEdges le l dg F back z).1,
    fun z => (a.legalEdges le l dg F back z).2,?_,?_,?_,fun z b x => (law b x).1 z,
    ?_,refD.2,?_,hf,refD.1,?_,le_max_of_le_left (by positivity),by linarith⟩
  · intro x y xy
    rw [le_div_iff₀ h,mul_comm]
    exact Cap12.edge a P hg half deg A T step small f Q hf hf0 hb num big sym low base code
      F density hd he hr hk host cl x y xy
  · intro x y xy
    exact le_max_of_le_right (commonMean a P hg half deg Y (radius P) av cl x y xy)
  · exact fun b x => le_max_of_le_left (law b x).2
  · intro b
    rw [abs_of_nonneg (by positivity),div_le_iff₀ h,one_mul]
    have:= card_le_card (sub b)
    rw [card_range] at this
    exact_mod_cast (by omega : (S b).card ≤ n)
  · exact le_of_add_le_add_left (survival a P hg half deg A T step small f Q hf hb num big m le_rfl)
  have:= P.db
  unfold C θ
  positivity
theorem floors (F : Finset (Sym2 (Fin n))) (h : 0 < (n:ℝ)) (D₀ W : ℝ)
    (pos : 0 < D₀) (top : D₀ ≤ 1) (fd : D₀ ≤ P.D)
    (be : P.β = D₀/2) (ka : P.κ = D₀^2/2)
    (w : 0 ≤ W) (rad : ∀ i < m, P.b i ≤ W) (small : P.η+W ≤ D₀^2/2)
    (dev : ∀ i j, |Cap07.Draw.common F i j - (if i=j then P.D else P.D^2)*n| ≤ P.η*n) :
    (∀ i < m, P.β ≤ P.D-(P.η+P.b i)) ∧
    (∀ x, |ref (Cap04.near F) (.inl x)-P.D| ≤ P.η) ∧
    (∀ i < m, ∀ x y, P.κ ≤ ref (Cap04.near F) (.inr (x,y))-P.b i) ∧
    ∀ x, ((Cap04.near F x).card:ℝ) ≤ 2*P.D*n:= by
  have diag (x) : |((Cap04.near F x).card:ℝ)-P.D*n| ≤ P.η*n:= by
    simpa [Cap07.Draw.common] using dev x x
  refine ⟨fun i hi => by nlinarith [rad i hi],?_,?_,?_⟩
  · intro x
    simp only [ref,SHst.test,SHst.frac,univ_inter,card_univ,Fintype.card_fin]
    rw [div_sub' h.ne',mul_comm (n:ℝ) P.D,abs_div,abs_of_pos h,div_le_iff₀ h]
    exact diag x
  · intro i hi x y
    have z:= (abs_le.mp (dev x y)).1
    simp only [ref,SHst.test,SHst.frac,univ_inter,card_univ,Fintype.card_fin]
    rw [le_sub_iff_add_le,le_div_iff₀ h]
    unfold Cap07.Draw.common at z
    have aux : P.κ+P.b i+P.η ≤ if x=y then P.D else P.D^2:= by
      split <;> nlinarith [rad i hi]
    refine le_trans (b:= (if x=y then P.D else P.D^2)*n-P.η*n) (by linarith [mul_le_mul_of_nonneg_right aux h.le]) ?_
    have zz:= neg_le_sub_iff_le_add.mp z
    rw [sub_le_iff_le_add]
    convert zz using 1
    congr!
  intro x
  have e : P.η ≤ P.D:= by nlinarith
  linarith [(abs_le.mp (diag x)).2,mul_le_mul_of_nonneg_right e h.le]
theorem affineWindow (half : 2*r ≤ n) (eta : 0 ≤ P.η) (base : 0 ≤ P.b 0)
    (step : ∀ i, P.b (i+1) = P.b i + 3*limit a P i) (j : ℕ) (hj : j ≤ m) :
    P.b j ≤ Real.exp (3*(2/P.β))*(P.b 0 +
      3*((slope P - 2*rate P*P.η)*r + m*fixed P)) +
      3*(2/P.β)*Real.exp (3*(2/P.β))*P.η:= by
  refine (windowBound a P half eta base step j hj).trans ?_
  have h : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  have b:= P.db
  have t : 2*(r:ℝ) ≤ n:= by exact_mod_cast half
  have le : rate P * (2*r) ≤ 2/P.β:= by
    unfold Cap12.rate
    rw [div_mul_eq_mul_div,div_le_iff₀ h]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  linarith only [mul_le_mul_of_nonneg_right le
    (by positivity : 0 ≤ 3*Real.exp (3*(2/P.β))*P.η)]
def radiusOut (R₀ B₀ B₁ v N : ℝ) : ℕ → ℝ
  | 0 => R₀
  | j+1 => radiusOut R₀ B₀ B₁ v N j + B₀ + B₁*((radiusOut R₀ B₀ B₁ v N j + v)/N)
theorem control (R₀ B₀ B₁ v : ℝ) (hv : 0 ≤ v) (h0 : v ≤ R₀)
    (hB : 0 ≤ B₀) (hC : 0 ≤ B₁) (hn : 0 < (n:ℝ)) (j : ℕ) (hj : j ≤ n) :
    let R:= radiusOut R₀ B₀ B₁ v n
    v ≤ R j ∧ (R j + v)/n ≤ Real.exp B₁*((R₀+v)/n+B₀) ∧
    B₀+B₁*((R j+v)/n) ≤ R (j+1)-R j:= by
  intro R
  have step (i) : R (i+1) = R i + B₀ + B₁*((R i+v)/n):= by unfold R; rw [radiusOut]
  have low (i) : v ≤ R i:= by
    induction i with
    | zero => exact h0
    | succ i ih =>
      rw [step]
      have:= hv.trans ih
      exact ih.trans ((le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right (by positivity)))
  refine ⟨low j,?_,by rw [step]; linarith⟩
  have b:= SStop.barrier (fun i => (R i+v)/n) (fun _ => B₀/n) (fun _ => B₁/n)
    (by have:= hv.trans (low 0); positivity) (fun _ => by positivity)
    (fun _ => by positivity) (fun i => by rw [step]; exact le_of_eq (by ring)) j
  rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at b
  have sc (x : ℝ) (hx : 0 ≤ x) : j*(x/n) ≤ x:= by
    rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm x]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hx
  have z : R 0 = R₀:= rfl
  rw [z] at b
  have:= hv.trans h0
  exact b.trans (mul_le_mul (Real.exp_le_exp.mpr (sc _ hC))
    (add_le_add le_rfl (sc _ hB)) (by positivity) (Real.exp_pos _).le)
theorem outerSixth (ζ : ℝ) (hn : 0 < (n:ℝ)) (size : m ≤ n)
    (big : 3*12^3 < ζ^6*n) :
    ((n:ℝ)^2+2*n)*(12*m)^3 < (ζ*n)^6:= by
  have h : (1:ℝ) ≤ n:= by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  calc
    _ ≤ 3*(n:ℝ)^2 * (12*n)^3:= by
      gcongr
      · nlinarith
    _ < _:= by linarith only [mul_lt_mul_of_pos_right big (by positivity : 0 < (n:ℝ)^5)]
theorem expense (D θ δ c f W Z e g : ℝ)
    (hf : 0 ≤ f) (small : f ≤ 1/2) (hd : 0 ≤ δ) (hc : 0 ≤ c)
    (edge : n*δ ≤ Z*W+e) (marks : c ≤ 2*W/3+g)
    (sq : θ^2*D^2*n ≤ 4/(n:ℝ)) :
    Cap08.toll n d D θ δ c f ≤ (4*Z+4/3)*W + (4*e+2*g+8*d*f+4/(n:ℝ)):= by
  have h : 0 < 1-f:= by linarith
  let y:= 2*n*δ+c+2*(2*d:ℝ)*f
  have pos : 0 ≤ y:= by unfold y; positivity
  have step : y/(1-f) ≤ 2*y:= (div_le_iff₀ h).mpr (by nlinarith)
  unfold y at step
  unfold Cap08.toll
  linarith only [step,edge,marks,sq]
theorem testsBound {ι : Type} [Fintype ι] (hi : Fintype.card ι ≤ n) :
    (Fintype.card (Tests n ((ι ⊕ ι) ⊕ (Fin n ⊕ Fin n))):ℝ) ≤ 6*n^2:= by
  simp [Tests]
  have h : (Fintype.card ι:ℝ) ≤ n:= by exact_mod_cast hi
  have t : (n:ℝ) ≤ (n:ℝ)^2:= by exact_mod_cast (show n ≤ n^2 by nlinarith)
  nlinarith
open Cap04 Cap07
theorem adaptive {S : Type} (N d : ℕ) (ok : ℕ → S → Prop)
    (F : S → Finset (E n)) (A : S → Marks n) (D : ℕ → ℝ)
    (z : S) (ζ R₀ B₀ B₁ τ : ℝ) (start : ok 0 z) (hz : 0 ≤ ζ) (hd : 0 < d)
    (hn : 0 < (n:ℝ)) (size : N ≤ n) (big : 3*12^3 < ζ^6*n)
    (h0 : 2*d*(ζ*n) ≤ R₀) (hB : 0 ≤ B₀) (hC : 0 ≤ B₁)
    (margin : Real.exp B₁*((R₀+2*d*(ζ*n))/n+B₀) ≤ τ)
    (init : ∀ k, |errorVec (F z) (D 0) (A z) k| ≤ R₀)
    (step : ∀ j < N, ∀ s, ok j s → ∀ η : ℝ, 0 ≤ η → η ≤ τ →
      (∀ k, |errorVec (F s) (D j) (A s) k| ≤ η*n) →
      ∃ (p : Law (Ω n)) (B : Ω n → Finset (E n)) (L : Ω n → Marks n) (r : Bool → ℝ)
        (θ δ c a : ℝ) (fail : Ω n → Prop) (next : Ω n → S),
      Data p (F s) B L r d θ δ c a fail ∧ D (j+1) = D j*(1-θ) ∧
      Cap08.toll n d (D j) θ δ c a ≤ B₀+B₁*η ∧
      ∀ x, 0 < p.p x → ¬fail x → ok (j+1) (next x) ∧
        F (next x) = F s \ B x ∧ A (next x) = fun b i => A s b i + L x b i - r b) :
    ∃ s, ok N s ∧ ∀ k, |errorVec (F s) (D N) (A s) k| ≤ τ*n:= by
  let v:= 2*(d:ℝ)*(ζ*n)
  let R:= radiusOut R₀ B₀ B₁ v n
  have hv : 0 ≤ v:= by unfold v; positivity
  have cap:= fun j (hj : j ≤ N) => control R₀ B₀ B₁ v hv h0 hB hC hn j (hj.trans size)
  refine (Cap08.simultaneous (Ω:= Ω n) N d ok F A D R z (ζ*n) start (by positivity) hd
    (outerSixth ζ hn size big) init (fun j hj => (cap j hj).1) ?_).imp ?_
  swap
  · rintro s ⟨hs,dev⟩
    exact ⟨hs,fun k => (dev k).trans ((div_le_iff₀ hn).mp ((cap N le_rfl).2.1.trans margin))⟩
  intro j hj s hs dev
  have h:= cap j hj.le
  have rpos : 0 ≤ R j:= hv.trans h.1
  obtain ⟨q,B,L,r,t,δ,c,f,bad,next,data,eq,cost,u⟩ :=
    step j hj s hs ((R j+v)/n) (by positivity) (h.2.1.trans margin)
      (fun k => by rw [div_mul_cancel₀ _ hn.ne']; exact dev k)
  exact ⟨q,B,L,r,t,δ,c,f,bad,next,data,eq,cost.trans h.2.2,u⟩
variable {g : ℕ → Fin n}
theorem terminalScore (S : Finset ℕ) (sub : S ⊆ range r) (T : Finset (Fin n))
    (z : Ω n) (clock : z.1.val = m) (inj : Set.InjOn (z.2.2 ∘ g) ↑(range r)) :
    let X:= S.image (z.2.2 ∘ g)
    Cap09.score g (a.past z.1.val) S T z =
      ((X ∩ T).card:ℝ) - X.card*(T.card/(n:ℝ)):= by
  intro X
  have eq : (S.filter fun i => z.2.2 (g i) ∈ T).image (z.2.2 ∘ g) = X ∩ T:= by
    ext y
    simp only [mem_image,mem_filter,mem_inter,X,Function.comp_apply]
    grind
  have eq' : X.card = S.card:= card_image_of_injOn (inj.mono (fun _ h => sub h))
  have size:= card_image_of_injOn (s:= S.filter fun i => z.2.2 (g i) ∈ T)
    (inj.mono (fun _ h => sub (mem_filter.mp h).1))
  rw [eq] at size
  unfold Cap09.score
  rw [clock,a.finish,inter_eq_right.mpr sub,sub_self,zero_mul,add_zero,eq',size,← sum_filter]
  simp
theorem terminalLoad {J : Fin n → Finset (Fin n)} (S : Finset ℕ) (sub : S ⊆ range r)
    (x : Fin n) (z : Ω n) (clock : z.1.val = m)
    (v : Valid p g J (a.past z.1.val) z) (inj : Set.InjOn (z.2.2 ∘ g) ↑(range r)) :
    loadAt a g J S x z = if x ∈ S.image (z.2.2 ∘ g) then 1 else 0:= by
  rw [loadAt,if_pos ⟨clock.le,v⟩,obsMark,terminalScore a S sub _ z clock inj]
  rw [card_image_of_injOn (inj.mono (fun _ h => sub h)),card_singleton]
  split
  · rename_i hx
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx),card_singleton]
    push_cast
    ring
  rename_i hx
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hx),card_empty]
  push_cast
  ring
theorem markedImage (v : ℕ → Fin k) (u : Fin k → Fin n) (S : Finset (Fin k))
    (sub : S ⊆ (range r).image v) :
    ((range r).filter fun i => v i ∈ S).image (u ∘ v) = S.image u:= by
  rw [← image_image]
  congr 1
  ext y
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨i,⟨_,hi⟩,rfl⟩
    exact hi
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub h)
  exact ⟨i,⟨hi,h⟩,rfl⟩
theorem transferTest (S : Finset ℕ) (sub : S ⊆ range r) (T : Finset (Fin n))
    (z : Ω n) (clock : z.1.val = m) (inj : Set.InjOn (z.2.2 ∘ g) ↑(range r))
    (b α : ℝ) (small : b ≤ α)
    (ok : |Cap09.score g (a.past z.1.val) S T z| < n*b) :
    let X:= S.image (z.2.2 ∘ g)
    ((X ∩ T).card:ℝ) ≤ X.card*T.card/(n:ℝ)+α*n:= by
  intro X
  rw [terminalScore a S sub T z clock inj] at ok
  unfold X
  rw [mul_div_assoc]
  linarith [(abs_lt.mp ok).2,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:= ℝ) n)]
end Cap13
end
open Finset SSt SRun SWlk SStop StarLocal Cap08 Cap09 Cap12 Cap13 Cap03 Cap04
open scoped Classical
noncomputable section
namespace Cap14
variable {n d K m r : ℕ} {p : ℕ → ℕ} {ι : Type} {k : ι → ℕ}
structure Spec (k : ι → ℕ) (n : ℕ) where
  graph : (i : ι) → SimpleGraph (Fin (k i))
  cut : (i : ι) → Finset (Fin (k i))
  src : (i : ι) → Bool → Finset (Fin (k i))
  target : Bool → Fin n → Finset (Fin n)
  host : Finset (E n)
  α : ℝ
structure State (k : ι → ℕ) (n : ℕ) where
  past : Finset ι
  map : (i : ι) → Fin (k i) → Fin n
variable (u : Spec k n) (s : State k n)
def add (i : ι) (v : Fin (k i) → Fin n) : State k n :=
  ⟨insert i s.past,Function.update s.map i v⟩
def block (i : ι):= edges (u.graph i) (u.cut i) (s.map i)
def free:= u.host \ s.past.biUnion (block u s)
def img (i : ι) (b : Bool):= (u.src i b).image (s.map i)
def charge (X : Finset (Fin n)) (x : Fin n) : ℝ :=
  (if x ∈ X then 1 else 0) - X.card/(n:ℝ)
def load : Marks n:= fun b x => ∑ i ∈ s.past, charge (img u s i b) x
def cross (α : ℝ) (X Y : Finset (Fin n)) :=
  ((X ∩ Y).card:ℝ) ≤ X.card*Y.card/(n:ℝ)+α*n
structure Good : Prop where
  inj : ∀ i ∈ s.past, Set.InjOn (s.map i) ↑(univ \ u.cut i)
  sub : ∀ i ∈ s.past, block u s i ⊆ u.host
  sep : ∀ i ∈ s.past, ∀ j ∈ s.past, i ≠ j → Disjoint (block u s i) (block u s j)
  fixed : ∀ i ∈ s.past, ∀ b x, cross u.α (img u s i b) (u.target b x)
  pairs : ∀ i ∈ s.past, ∀ j ∈ s.past, i ≠ j → ∀ b, cross u.α (img u s i b) (img u s j b)
theorem update (i : ι) (fresh : i ∉ s.past) (v : Fin (k i) → Fin n) :
    free u (add s i v) = free u s \ edges (u.graph i) (u.cut i) v ∧
    ∀ b x, load u (add s i v) b x =
      load u s b x + charge ((u.src i b).image v) x:= by
  have old (j) (hj : j ∈ s.past) : (add s i v).map j = s.map j :=
    by simp [add,show j ≠ i by rintro rfl; contradiction]
  have cur : (add s i v).map i = v:= by simp [add]
  constructor
  · have eq : s.past.biUnion (block u (add s i v)) = s.past.biUnion (block u s):= by
      apply biUnion_congr rfl
      intro j hj
      rw [block,block,old j hj]
    unfold free
    rw [show (add s i v).past = insert i s.past from rfl,biUnion_insert,eq,block,cur]
    ext z
    simp only [mem_sdiff,mem_union]
    tauto
  intro b x
  unfold load
  rw [show (add s i v).past = insert i s.past from rfl,sum_insert fresh,img,cur,add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [img,img,old j hj]
theorem advance (ok : Good u s) (i : ι) (fresh : i ∉ s.past) (v : Fin (k i) → Fin n)
    (inj : Set.InjOn v ↑(univ \ u.cut i))
    (sub : edges (u.graph i) (u.cut i) v ⊆ free u s)
    (fixed : ∀ b x, cross u.α ((u.src i b).image v) (u.target b x))
    (pairs : ∀ j ∈ s.past, ∀ b, cross u.α ((u.src i b).image v) (img u s j b)) :
    Good u (add s i v):= by
  have old (j) (hj : j ∈ s.past) : (add s i v).map j = s.map j :=
    by simp [add,show j ≠ i by rintro rfl; contradiction]
  have cur : (add s i v).map i = v:= by simp [add]
  have sep (j) (hj : j ∈ s.past) :
      Disjoint (edges (u.graph i) (u.cut i) v) (block u s j):= by
    exact disjoint_left.mpr fun _ he hj' =>
      (mem_sdiff.mp (sub he)).2 (mem_biUnion.mpr ⟨j,hj,hj'⟩)
  have prev (j) (hj : j ∈ s.past) : block u (add s i v) j = block u s j:= by
    rw [block,block,old j hj]
  have now : block u (add s i v) i = edges (u.graph i) (u.cut i) v:= by rw [block,cur]
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rwa [cur]
    rw [old j h]
    exact ok.inj j h
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rw [now]
      exact sub.trans sdiff_subset
    rw [prev j h]
    exact ok.sub j h
  · intro j hj l hl ne
    rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hl with e|e
    · exact (ne (h.trans e.symm)).elim
    · rw [h,now,prev l e]; exact sep l e
    · rw [e,now,prev j h]; exact (sep j h).symm
    rw [prev j h,prev l e]; exact ok.sep j h l e ne
  · intro j hj b x
    rcases mem_insert.mp hj with h|h
    · rw [h,img,cur]; exact fixed b x
    rw [img,old j h]; exact ok.fixed j h b x
  intro j hj l hl ne b
  rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hl with e|e
  · exact (ne (h.trans e.symm)).elim
  · rw [h,img,img,cur,old l e]; exact pairs l e b
  · rw [e,img,img,cur,old j h,cross,inter_comm,mul_comm]; exact pairs j h b
  rw [img,img,old j h,old l e]; exact ok.pairs j h l e ne b
theorem volume (ok : Good u s)
    (tree : ∀ i, (u.graph i).IsTree)
    (cut : ∀ i, ∃ P, Cut (u.graph i) (u.cut i) P) (x : Fin n) :
    (free u s).card + ∑ i ∈ s.past, (k i - 1 - (u.cut i).card) = u.host.card:= by
  have sep : (↑s.past : Set ι).PairwiseDisjoint (block u s) :=
    fun i hi j hj ne => ok.sep i hi j hj ne
  have sub : s.past.biUnion (block u s) ⊆ u.host:= by
    intro e he
    obtain ⟨i,h,b⟩ := mem_biUnion.mp he
    exact ok.sub i h b
  have eq:= (Cap06.account s.past (block u s) u.host sep sub).1
  refine Eq.trans ?_ eq
  apply congrArg (fun t => (free u s).card + t)
  apply sum_congr rfl
  intro i hi
  obtain ⟨P,c⟩ := cut i
  have z:= (Cap06.oneCost c (ok.inj i hi) (tree i) x).1
  unfold block
  omega
def start (x : Fin n) : State k n:= ⟨∅,fun _ _ => x⟩
theorem init (x : Fin n) :
    Good u (start x) ∧ free u (start x) = u.host ∧ load u (start x) = fun _ _ => 0:= by
  refine ⟨?_,by simp [free,start],?_⟩
  · constructor <;> simp [start]
  funext b y
  simp [load,start]
abbrev Idx (ι : Type) (n : ℕ):= (ι ⊕ ι) ⊕ (Fin n ⊕ Fin n)
def side : Idx ι n → Bool
  | .inl (.inl _) | .inr (.inl _) => false
  | .inl (.inr _) | .inr (.inr _) => true
def dest : Idx ι n → Finset (Fin n)
  | .inl (.inl j) => img u s j false
  | .inl (.inr j) => img u s j true
  | .inr (.inl x) => u.target false x
  | .inr (.inr x) => u.target true x
theorem fromTests (ok : Good u s) (i : ι) (fresh : i ∉ s.past) (v : Fin (k i) → Fin n)
    (inj : Set.InjOn v ↑(univ \ u.cut i))
    (sub : edges (u.graph i) (u.cut i) v ⊆ free u s)
    (test : ∀ j, cross u.α ((u.src i (side j)).image v) (dest u s j)) :
    Good u (add s i v):= by
  apply advance u s ok i fresh v inj sub
  · intro b x
    cases b
    · exact test (.inr (.inl x))
    exact test (.inr (.inr x))
  intro j _ b
  cases b
  · exact test (.inl (.inl j))
  exact test (.inl (.inr j))
variable (i : ι) (le : k i ≤ n) (v : ℕ → Fin (k i))
  (a : Calendar p d K (range r) m) (P : Params n d K)
def positions (r : ℕ) (b : Bool):= (range r).filter fun j => v j ∈ u.src i b
theorem realization (ok : Good u s) (fresh : i ∉ s.past)
    (cover : (range r).image v = univ \ u.cut i)
    (src : ∀ b, u.src i b ⊆ univ \ u.cut i)
    (z : Ω n) (clock : z.1.val = m)
    (valid : Valid p (labels le v) (near (free u s)) (a.past z.1.val) z)
    (inj : Set.InjOn (z.2.2 ∘ labels le v) ↑(range r))
    (small : P.b m ≤ u.α)
    (pass : ¬bad (tests a (labels le v) (near (free u s))
      (fun j => positions u i v r (side j)) (dest u s)) (radius P) z)
    (B : Finset (E n)) (sub : B ⊆ free u s)
    (eq : (↑B : Set _) = body (u.graph i) (u.cut i) (outMap le z)) :
    let t:= add s i (outMap le z)
    Good u t ∧ free u t = free u s \ B ∧
    load u t = fun b x => load u s b x +
      loadAt a (labels le v) (near (free u s)) (positions u i v r b) x z -
      (positions u i v r b).card/(n:ℝ):= by
  intro t
  have be : B = edges (u.graph i) (u.cut i) (outMap le z):= by
    ext e
    rw [mem_edges,← eq]; rfl
  have sm (b) : positions u i v r b ⊆ range r:= filter_subset _ _
  have im (b) : (positions u i v r b).image (z.2.2 ∘ labels le v) =
      (u.src i b).image (outMap le z) :=
    markedImage v (outMap le z) _ (by rw [cover]; exact src b)
  have vi:= readInj valid
  rw [clock,a.finish,cover] at vi
  have upd:= update u s i fresh (outMap le z)
  refine ⟨fromTests u s ok i fresh _ vi (be ▸ sub) ?_,upd.1.trans (by rw [be]),?_⟩
  · intro j
    have h : |Cap09.score (labels le v) (a.past z.1.val) (positions u i v r (side j))
        (dest u s j) z| < n*P.b z.1.val:= lt_of_not_ge fun h => pass ⟨.inr j,h⟩
    have e:= transferTest a _ (sm (side j)) (dest u s j) z clock inj _ u.α
      (by rw [clock]; exact small) h
    rw [← im]
    exact e
  funext b x
  unfold t
  rw [upd.2,terminalLoad a _ (sm b) x z clock valid inj,← im,charge,
    card_image_of_injOn (inj.mono (fun _ h => sm b h))]
  ring
def price (F : Finset (E n)) (f : ℝ) :=
  let θ:= ((r-1:ℕ):ℝ)/F.card
  let C:= 2/P.β
  let U:= ∑ j ∈ range m, limit a P j
  let D:= ∑ j ∈ range m, budget a P j
  Cap08.toll n d P.D θ
    ((2*d*C*U + 4*(D+f)/P.β + max (2*C*(2*C)) (1/P.β)/K + θ)/n)
    (max (2*U) (r*((d+1:ℝ)*((d+1:ℝ)*pairCost P)))) f
set_option maxHeartbeats 2400000 in
include le in
theorem transition [Fintype ι] (ok : Good u s) (fresh : i ∉ s.past)
    (tree : (u.graph i).IsTree) {parent : Fin (k i) → Fin (k i)}
    (cut : Cut (u.graph i) (u.cut i) parent)
    (l : Listing (u.graph i) (univ \ u.cut i) r v p)
    (cover : (range r).image v = univ \ u.cut i)
    (src : ∀ b, u.src i b ⊆ univ \ u.cut i)
    (dg : (u.graph i).maxDegree ≤ d) (dt : 3 ≤ (d:ℝ)) (half : 2*r ≤ n)
    (step : ∀ j < m, P.b (j+1) = P.b j + 3*limit a P j)
    (f : ℝ) (hf : f < 1) (hf0 : 0 ≤ f) (hb : 0 < P.b 0)
    (num : Fintype.card ι ≤ n)
    (big : 2*6*6^3*(width d K)^6 ≤ f*(P.b 0)^6*n)
    (small : P.b m ≤ u.α)
    (low : ∀ j < m, P.β ≤ P.D - (P.η+P.b j))
    (base : ∀ x, |ref (near (free u s)) (.inl x)-P.D| ≤ P.η)
    (code : ∀ j < m, ∀ x y, P.κ ≤ ref (near (free u s)) (.inr (x,y))-P.b j)
    (density : P.D = (free u s).card/((n:ℝ)*(n-1)/2))
    (hd : P.β ≤ P.D) (he : 0 < ((free u s).card:ℝ)) (hr : 0 < r) (hk : 0 < (K:ℝ))
    (loopless : ∀ x, s(x,x) ∉ free u s)
    (large : 2 ≤ P.D*(n-1)) (upper : ∀ x, ((near (free u s) x).card:ℝ) ≤ 2*P.D*n) :
    ∃ (q : Law (Ω n)) (B : Ω n → Finset (E n)) (L : Ω n → Marks n) (w : Bool → ℝ)
      (δ c : ℝ) (fail : Ω n → Prop) (next : Ω n → State k n),
      Data q (free u s) B L w d (((r-1:ℕ):ℝ)/(free u s).card) δ c f fail ∧
      Cap08.toll n d P.D (((r-1:ℕ):ℝ)/(free u s).card) δ c f = price (r:= r) a P (free u s) f ∧
      ∀ z, 0 < q.p z → ¬fail z → Good u (next z) ∧ (next z).past = insert i s.past ∧
        free u (next z) = free u s \ B z ∧
        load u (next z) = fun b x => load u s b x + L z b x - w b:= by
  let S:= positions u i v r
  let A:= fun j : Idx ι n => S (side j)
  let F:= free u s
  let J:= near F
  let Y:= tests a (labels le v) J A (dest u s)
  have sym : ∀ x y, y ∈ J x ↔ x ∈ J y:= by
    intro x y
    rw [near_iff,near_iff,Sym2.eq_swap]
  have host : ∀ x y, s(x,y) ∈ F → x ≠ y ∧ y ∈ J x ∧ x ∈ J y:= by
    intro x y h
    exact ⟨fun e => loopless x (e ▸ h),near_iff.mpr h,(sym x y).mp (near_iff.mpr h)⟩
  have data:= insertion a P A (dest u s) le l dg dt half step
    (fun j => (card_le_card (show A j ⊆ range r from filter_subset _ _)).trans
      (by rw [card_range]; omega)) f 6 hf hf0 hb (testsBound num) big sym low base code
    F density hd he hr hk host (fun _ _ => near_iff.mp) large upper S (fun _ => filter_subset _ _)
  refine ⟨_,_,_,_,_,_,_,fun z => add s i (outMap le z),data,rfl,?_⟩
  intro z hz good
  have mn:= a.steps
  rw [card_range] at mn
  have h : m ≤ n:= by omega
  have hg:= l.labelsInj le
  have av:= available a P hg half A (dest u s) sym low base code
  have hg' := a.supported hg _ Y (radius P) h av m le_rfl z hz
  have eq:= (a.terminalBody Y (radius P) _ le tree cut l cover h av z hz good).1
  have inj:= (a.readable (J:= J) hg l z).2.1
  have vis:= (a.observed Y (radius P) _ hg h av m le_rfl z hz).2 good
  rw [vis,a.finish] at inj
  have out:= realization u s i le v a P ok fresh cover src z (hg'.2.2 good)
    hg'.2.1 inj small good _ (data.sub z) eq
  exact ⟨out.1,rfl,out.2⟩
def cost (i : ι):= k i - 1 - (u.cut i).card
def count (H : Finset ι) : ℝ:= u.host.card - ∑ i ∈ H, (cost u i : ℝ)
def density (H : Finset ι):= count u H / ((n:ℝ)*(n-1)/2)
theorem count_eq (ok : Good u s) (tree : ∀ i, (u.graph i).IsTree)
    (cut : ∀ i, ∃ P, Cut (u.graph i) (u.cut i) P) (x : Fin n) :
    count u s.past = (free u s).card:= by
  unfold count cost
  rw [← Nat.cast_sum,← volume u s ok tree cut x,Nat.cast_add,add_sub_cancel_right]
theorem nextDensity (ok : Good u s) (tree : ∀ i, (u.graph i).IsTree)
    (cut : ∀ i, ∃ P, Cut (u.graph i) (u.cut i) P) (x : Fin n)
    (fresh : i ∉ s.past) (pos : 0 < ((free u s).card:ℝ)) :
    density u (insert i s.past) =
      density u s.past*(1-(cost u i:ℝ)/(free u s).card):= by
  have z : count u (insert i s.past) = count u s.past - cost u i:= by
    unfold count
    rw [sum_insert fresh]
    ring
  unfold density
  rw [z,count_eq u s ok tree cut x,div_mul_eq_mul_div,mul_sub _ 1,mul_one,mul_div_cancel₀ _ pos.ne']
def Bounds (F : Finset (E n)) (D η B₀ B₁ : ℝ) : Prop :=
  ∃ (P : Params n d K) (f W : ℝ),
    P.D = D ∧ P.η = η ∧
    (∀ j, P.b (j+1) = P.b j + 3*limit a P j) ∧
    f < 1 ∧ 0 ≤ f ∧ 0 < P.b 0 ∧
    2*6*6^3*(width d K)^6 ≤ f*(P.b 0)^6*n ∧
    (∀ j ≤ m, P.b j ≤ W) ∧ W ≤ u.α ∧
    0 ≤ W ∧ η+W ≤ 2*P.β^2 ∧ P.κ = 2*P.β^2 ∧ 2*P.β ≤ D ∧ 2*P.β ≤ 1 ∧
    2 ≤ D*(n-1) ∧ price a P F f ≤ B₀+B₁*η
set_option maxHeartbeats 3200000 in
theorem packing [Fintype ι] (N d K : ℕ) (H : ℕ → Finset ι)
    (empty : H 0 = ∅) (order : ∀ j < N, ∃ i ∉ H j, H (j+1) = insert i (H j))
    (tree : ∀ i, (u.graph i).IsTree) (deg : ∀ i, (u.graph i).maxDegree ≤ d)
    (cut : ∀ i, ∃ P, Cut (u.graph i) (u.cut i) P)
    (mark : ∀ i b, u.src i b ⊆ univ \ u.cut i)
    (half : ∀ i, 2*k i ≤ n) (dt : 3 ≤ d) (hk : 0 < K)
    (simple : ∀ x, s(x,x) ∉ u.host) (num : Fintype.card ι ≤ n)
    (x : Fin n) (ζ R₀ B₀ B₁ τ : ℝ) (hz : 0 ≤ ζ)
    (hn : 0 < (n:ℝ)) (size : N ≤ n) (big : 3*12^3 < ζ^6*n)
    (h0 : 2*d*(ζ*n) ≤ R₀) (hB : 0 ≤ B₀) (hC : 0 ≤ B₁)
    (margin : Real.exp B₁*((R₀+2*d*(ζ*n))/n+B₀) ≤ τ)
    (initial : ∀ t, |errorVec u.host (density u ∅) (fun _ _ => 0) t| ≤ R₀)
    (bounds : ∀ j < N, ∀ F : Finset (E n), (F.card:ℝ) = count u (H j) →
      ∀ η : ℝ, 0 ≤ η → η ≤ τ → ∀ {r m : ℕ} {p : ℕ → ℕ},
      2*r ≤ n → 0 < r → (m-1)*K < r → ∀ a : Calendar p d K (range r) m,
        Bounds u a F (density u (H j)) η B₀ B₁) :
    ∃ s : State k n, (Good u s ∧ s.past = H N) ∧
      ∀ t, |errorVec (free u s) (density u (H N)) (load u s) t| ≤ τ*n:= by
  obtain ⟨gs,fs,ls⟩ := init u x
  refine adaptive N d (fun j s => Good u s ∧ s.past = H j) (free u) (load u)
    (fun j => density u (H j)) (start x) ζ R₀ B₀ B₁ τ ⟨gs,empty.symm⟩ hz
    (by omega) hn size big h0 hB hC margin (by rw [fs,ls,empty]; exact initial) ?_
  rintro j hj s ⟨hs,eq⟩ η hη hτ dev
  obtain ⟨i,hi,ins⟩ := order j hj
  obtain ⟨parent,cp⟩ := cut i
  obtain ⟨v,p,q,l,cov,sch,qk⟩ := Cap09.schedule (tree i) cp (deg i) K
  obtain ⟨cal⟩ := calendar sch
  have hv:= half i
  have len : 2*(univ \ u.cut i).card ≤ n:= by
    have b:= card_le_univ (univ \ u.cut i)
    rw [Fintype.card_fin] at b
    omega
  have e:= count_eq u s hs tree cut x
  rw [eq] at e
  obtain ⟨P,f,W,pd,pe,recB,hf,hf0,hb,big',rad,sm,wp,small,ka,be,top,lg,costB⟩ :=
    bounds j hj _ e.symm η hη hτ len (by omega) qk cal
  rw [← pd] at be lg dev
  have dens : P.D = (free u s).card/((n:ℝ)*(n-1)/2):= by rw [pd,density,e]
  have pos : 0 < ((free u s).card:ℝ):= by
    by_contra! neg
    have zero:= le_antisymm neg (Nat.cast_nonneg _)
    rw [dens,zero,zero_div,zero_mul] at lg
    norm_num at lg
  have b:= P.db
  obtain ⟨low,base,code,upper⟩ := floors P (free u s) hn (2*P.β) W (by positivity)
    top be (by ring) (by rw [ka]; ring) wp (fun j h => rad j h.le)
    (by rw [pe]; linarith) (fun i j => by rw [pe]; exact dev (.inl (i,j)))
  have fresh : i ∉ s.past:= by rwa [eq]
  obtain ⟨μ,B,L,w,δ,c,fail,next,data,toll,legal⟩ :=
    transition u s i (by omega) v cal P hs fresh (tree i) cp l cov (mark i) (deg i)
      (by exact_mod_cast dt) len (fun j _ => recB j) f hf hf0 hb num big'
      ((rad _ le_rfl).trans sm) low base code dens (by linarith) pos (by omega)
      (by exact_mod_cast hk) (fun z h => simple z (mem_sdiff.mp h).1) lg upper
  refine ⟨μ,B,L,w,_,δ,c,f,fail,next,data,?_,?_,?_⟩
  · rw [ins,← eq,nextDensity u s i hs tree cut x fresh pos]
    have cst : cost u i = (univ \ u.cut i).card - 1:= by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cost]
      omega
    rw [cst]
  · rw [← pd,toll]; exact costB
  intro z hz' good
  obtain ⟨g,r',fr,ld⟩ := legal z hz' good
  exact ⟨⟨g,by rw [r',eq,ins]⟩,fr,ld⟩
def window (n d K : ℕ) (β ε σ : ℝ) (t : ℕ) :=
  let C:= 2/β
  let ρ:= C/n
  let mat:= 2*((1+d*K:ℕ):ℝ)^2*ρ^2+ρ*ε
  let raw:= ρ*(1/β^2)*(((d+1)^(2*t):ℕ):ℝ)
  Real.exp (3*C)*(σ+3*(mat*(n/2:ℝ)+(1+(n:ℝ)/(2*K))*raw))
def growth (β : ℝ):= 3*(2/β)*Real.exp (3*(2/β))
theorem uniformWindow (half : 2*r ≤ n) (hk : 0 < K) (sz : (m-1)*K < r)
    (eta : 0 ≤ P.η) (base : 0 ≤ P.b 0)
    (step : ∀ i, P.b (i+1) = P.b i + 3*limit a P i) (j : ℕ) (hj : j ≤ m) :
    P.b j ≤ window n d K P.β P.ε (P.b 0) P.t + growth P.β*P.η:= by
  have h : (r:ℝ) ≤ n/2:= by
    have : 2*(r:ℝ) ≤ n:= by exact_mod_cast half
    linarith
  have mm : (m:ℝ) ≤ 1+(n:ℝ)/(2*K):= by
    rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    have z : m*K ≤ r+K:= by rw [Nat.sub_mul,one_mul] at sz; omega
    have zz : (m:ℝ)*K ≤ r+K:= by exact_mod_cast z
    linarith
  refine (affineWindow a P half eta base step j hj).trans (add_le_add ?_ le_rfl)
  have hb:= P.db
  have e:= P.de
  have eq : slope P - 2*rate P*P.η = 2*((1+d*K:ℕ):ℝ)^2*(rate P)^2+rate P*P.ε:= by
    unfold Cap12.slope; ring
  rw [eq]
  unfold window Cap12.fixed Cap12.rate
  dsimp only
  gcongr
include a in
theorem parameters (n : ℕ) (β ε σ D η : ℝ) (t : ℕ)
    (hb : 0 < β) (he : 0 ≤ ε) (hs : 0 < σ) (hη : 0 ≤ η)
    (large : 2*(1+d*K) < n) (room : 2*(2/β)*((1+d*K:ℕ):ℝ)^2 ≤ n)
    (fl : 2 ≤ 2*β^2*((n:ℝ)/2)) (dec : (1-2*β^2*β/2)^t*(1/β^2) ≤ ε) :
    ∃ P : Params n d K, P.D = D ∧ P.η = η ∧ P.β = β ∧ P.κ = 2*β^2 ∧
      P.ε = ε ∧ P.t = t ∧ P.b 0 = σ ∧
      ∀ i, P.b (i+1) = P.b i + 3*limit a P i:= by
  let ρ:= (2/β)/n
  let cost:= fun i (y : ℝ) =>
    let l : ℝ:= (a.block i).card
    2*l*ρ^2*l^2 + ρ*(l*(ε+2*(η+y))+(1/β^2)*(((d+1)^(2*t):ℕ):ℝ))
  let b : ℕ → ℝ:= Nat.rec σ (fun i y => y+3*cost i y)
  have pos (i : ℕ) : 0 ≤ b i:= by
    induction i with
    | zero => exact hs.le
    | succ i ih =>
      change 0 ≤ b i + 3*cost i (b i)
      unfold cost ρ
      dsimp only
      positivity
  exact ⟨⟨β,2*β^2,ε,η,D,t,b,hb,by positivity,he,fun i => add_nonneg hη (pos i),
    large,room,fl,dec⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
theorem totals (half : 2*r ≤ n) (base : 0 ≤ P.b 0)
    (step : ∀ i, P.b (i+1) = P.b i + 3*limit a P i) (W : ℝ) (cap : P.b m ≤ W) :
    (∑ i ∈ range m, limit a P i) ≤ W/3 ∧
    (∑ i ∈ range m, budget a P i) ≤ 2*W/3 + ((1+d*K:ℕ):ℝ)*(2/P.β)^2/n:= by
  have z:= Cap11.telescope (m:= m) P.b (limit a P) (fun i _ => step i)
  have hn : 0 < (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 0 < n)
  have sq:= a.squares
  rw [card_range] at sq
  have q : 2*(∑ i ∈ range m, ((a.block i).card:ℝ)^2) ≤ ((1+d*K:ℕ):ℝ)*n:= by
    have h:= Nat.mul_le_mul_left 2 sq
    rw [mul_left_comm 2 (1+d*K) r] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ half)
  refine ⟨by linarith,?_⟩
  simp only [Cap12.budget,sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add (by linarith) ?_
  apply le_trans (mul_le_mul_of_nonneg_right q (sq_nonneg (rate P)))
  unfold Cap12.rate
  exact le_of_eq (by field_simp)
def coef (d : ℕ) (β : ℝ):= 2*d*(2/β)/3+8/(3*β)
def tailE (n d K : ℕ) (β f : ℝ) :=
  let C:= 2/β
  4*((((1+d*K:ℕ):ℝ)*C^2/n)+f)/β + max (2*C*(2*C)) (1/β)/K + 1/(β*(n-1))
def tailG (n d : ℕ) (β : ℝ) :=
  ((d:ℝ)+1)^2*(max (2*(2/β)*(2*(2/β))) 1+1)/(2*n)
def fee (n d K : ℕ) (β f : ℝ) :=
  4*tailE n d K β f + 2*tailG n d β + 8*d*f + 4/n
theorem fractions (F : Finset (E n)) (D β : ℝ) (hb : 0 < β) (hd : β ≤ D)
    (h : 2 ≤ (n:ℝ)) (half : 2*r ≤ n)
    (density : D = F.card/((n:ℝ)*(n-1)/2)) :
    let θ:= ((r-1:ℕ):ℝ)/F.card
    θ ≤ 1/(β*(n-1)) ∧ θ^2*D^2*n ≤ 4/n:= by
  intro θ
  have hn : 0 < (n:ℝ):= by linarith
  have hn' : 0 < (n:ℝ)-1:= by linarith
  have e:= (eq_div_iff (by positivity)).mp density
  have pos : 0 < (F.card:ℝ):= by rw [← e]; have:= hb.trans_le hd; positivity
  have nt : 0 ≤ θ:= by unfold θ; positivity
  have q : 2*((r-1:ℕ):ℝ) ≤ n:= by exact_mod_cast (by omega : 2*(r-1) ≤ n)
  have k : θ*D*((n:ℝ)-1) ≤ 1:= by
    apply le_of_mul_le_mul_right _ hn
    rw [one_mul,show θ*D*(n-1)*n = 2*θ*F.card by rw [← e]; ring]
    unfold θ
    rwa [mul_assoc,div_mul_cancel₀ _ pos.ne']
  constructor
  · rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd nt) hn'.le).trans k
  have u : θ*D*n ≤ 2:= by
    nlinarith [mul_nonneg (mul_nonneg nt (hb.le.trans hd)) (sub_nonneg.mpr h)]
  rw [le_div_iff₀ hn]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg (mul_nonneg nt (hb.le.trans hd)) hn.le) u 2]
set_option maxHeartbeats 1600000 in
theorem priceBound (F : Finset (E n)) (f W : ℝ)
    (density : P.D = F.card/((n:ℝ)*(n-1)/2)) (hd : P.β ≤ P.D)
    (half : 2*r ≤ n) (base : 0 ≤ P.b 0)
    (step : ∀ i, P.b (i+1) = P.b i + 3*limit a P i) (cap : P.b m ≤ W)
    (hf : 0 ≤ f) (small : f ≤ 1/2) :
    price a P F f ≤ (4*coef d P.β + 4/3)*W + fee n d K P.β f:= by
  have b:= P.db
  have h : 2 ≤ (n:ℝ):= by exact_mod_cast (by have:= P.large; omega : 2 ≤ n)
  have hn : 0 < (n:ℝ):= by linarith
  obtain ⟨th,sq⟩ := fractions F P.D P.β b hd h half density
  obtain ⟨hu,he⟩ := totals a P half base step W cap
  have nu : 0 ≤ ∑ j ∈ range m, limit a P j:= sum_nonneg fun i _ => nonneg a P i
  have ne : 0 ≤ ∑ j ∈ range m, Cap12.budget a P j:= by
    apply sum_nonneg
    intro i _
    have:= nonneg a P i
    unfold Cap12.budget
    positivity
  unfold price fee
  dsimp only
  refine expense _ _ _ _ _ _ _ _ _ hf small (by positivity) (le_max_of_le_left (by positivity)) ?_ ?_ sq
  · rw [mul_div_cancel₀ _ hn.ne']
    unfold coef tailE
    dsimp only
    have x:= mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*d*(2/P.β))
    have y:= div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add he (le_refl f)) (by norm_num : (0:ℝ) ≤ 4)) b.le
    rw [show 8/(3*P.β) = 8/3/P.β by field_simp]
    refine le_trans (add_le_add (add_le_add (add_le_add x y) (le_refl (max (2*(2/P.β)*(2*(2/P.β))) (1/P.β)/K))) th) ?_
    exact le_of_eq (by ring)
  have hw : 0 ≤ W:= by linarith
  have ng : 0 ≤ tailG n d P.β:= by unfold tailG; positivity
  refine max_le (by linarith) (le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ 2*W/3)))
  have hr : (r:ℝ) ≤ n/2:= by
    have q : 2*(r:ℝ) ≤ n:= by exact_mod_cast half
    linarith
  unfold pairCost tailG
  refine le_trans (mul_le_mul_of_nonneg_right hr (by positivity)) ?_
  exact le_of_eq (by field_simp)
set_option maxHeartbeats 1200000 in
theorem sufficient (F : Finset (E n)) (β ε σ D η τ f B₀ B₁ : ℝ) (t : ℕ)
    (half : 2*r ≤ n) (hk : 0 < K) (sz : (m-1)*K < r)
    (hb : 0 < β) (he : 0 ≤ ε) (hs : 0 < σ) (hη : 0 ≤ η) (hτ : η ≤ τ)
    (large : 2*(1+d*K) < n) (room : 2*(2/β)*((1+d*K:ℕ):ℝ)^2 ≤ n)
    (fl : 2 ≤ 2*β^2*((n:ℝ)/2)) (dec : (1-2*β^2*β/2)^t*(1/β^2) ≤ ε)
    (density : D = F.card/((n:ℝ)*(n-1)/2)) (hd : 2*β ≤ D)
    (top : 2*β ≤ 1) (lg : 2 ≤ D*(n-1))
    (hf : 0 ≤ f) (small : f ≤ 1/2)
    (big : 2*6*6^3*(width d K)^6 ≤ f*σ^6*n)
    (cap : window n d K β ε σ t + growth β*τ ≤ u.α)
    (gap : τ + (window n d K β ε σ t + growth β*τ) ≤ 2*β^2)
    (cost0 : (4*coef d β + 4/3)*window n d K β ε σ t + fee n d K β f ≤ B₀)
    (cost1 : (4*coef d β + 4/3)*growth β ≤ B₁) :
    Bounds u a F D η B₀ B₁:= by
  obtain ⟨P,pd,pe,pb,pk,ep,pt,b0,step⟩ := Cap14.parameters a n β ε σ D η t hb he hs hη
    large room fl dec
  let W:= window n d K β ε σ t + growth β*η
  have rad (j) (hj : j ≤ m) : P.b j ≤ W:= by
    have h:= uniformWindow a P half hk sz (by rwa [pe]) (by rw [b0]; exact hs.le) step j hj
    rwa [pb,ep,b0,pt,pe] at h
  have mon : W ≤ window n d K β ε σ t + growth β*τ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ (by unfold growth; positivity))
  refine ⟨P,f,W,pd,pe,step,by linarith,hf,by rwa [b0],by rwa [b0],rad,mon.trans cap,
    (by rw [← b0] at hs; exact hs.le.trans (rad 0 (Nat.zero_le _))),
    by rw [pb]; exact (add_le_add hτ mon).trans gap,by rw [pk,pb],by rwa [pb],by rwa [pb],lg,?_⟩
  have pr:= priceBound a P F f W (pd.trans density) (by rw [pb,pd]; linarith)
    half (by rw [b0]; exact hs.le) step (rad m le_rfl) hf small
  rw [pb] at pr
  refine pr.trans ?_
  unfold W
  linarith only [cost0,mul_le_mul_of_nonneg_right cost1 hη]
end Cap14
end
open Finset Cap03 Cap04 Cap05 Cap06 Cap08 Cap13 Cap14
open scoped Classical
noncomputable section
namespace Cap15
variable {n : ℕ} {ι : Type}
theorem enumeration (U : Finset ι) :
    ∃ H : ℕ → Finset ι, H 0 = ∅ ∧ H U.card = U ∧ (∀ j, H j ⊆ U) ∧
      ∀ j < U.card, ∃ i ∉ H j, H (j+1) = insert i (H j):= by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, rfl, rfl, fun _ => Subset.rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨H,h0,hs,sub,ord⟩ := ih
    rw [card_insert_of_notMem hi]
    refine ⟨fun j => if j ≤ S.card then H j else insert i S, by simp [h0], by simp, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact (sub j).trans (subset_insert _ _)
      · exact Subset.rfl
    intro j hj
    by_cases h : j < S.card
    · simp only [if_pos h.le, if_pos (show j+1 ≤ S.card from h)]
      exact ord j h
    · have : j = S.card:= by omega
      subst j
      simp only [le_refl, if_true, hs, Nat.not_succ_le_self, if_false]
      exact ⟨i, hi, rfl⟩
theorem column (U J : Finset ι) (sub : J ⊆ U) (Y X : ι → Finset (Fin n))
    (eq : ∀ i ∈ J, Y i = X i) (nil : ∀ i ∉ J, Y i = ∅) (z : Fin n) :
    ∑ i ∈ U, Cap14.charge (Y i) z =
      ((col X J z).card : ℝ) - (∑ i ∈ J, ((X i).card : ℝ))/n:= by
  rw [← sum_subset sub (fun i _ hi => show Cap14.charge (Y i) z = 0 by simp [nil i hi,Cap14.charge])]
  rw [sum_congr rfl (fun i hi => congrArg (fun V => Cap14.charge V z) (eq i hi))]
  simp only [Cap14.charge, sum_sub_distrib, ← sum_div, col, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]
variable {I : Finset ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (A : (i : I) → Finset (Fin i)) (P : (i : I) → Fin i → Fin i)
    (J : Finset I) (L : Finset ℕ) (R G : SimpleGraph (Fin n)) (W : Rel n) (α : ℝ)
def active (I L : Finset ℕ):= (univ : Finset I).filter fun i => i.val ∉ L
def spec : Spec (fun i : I => i.val) n :=
  ⟨fun i => T i, A, fun i b => if i ∈ J then
    (if b then univ \ A i else (A i).image (P i)) else ∅,
   fun b z => if b then out G.edgeFinset W z else near G.edgeFinset z,
   R.edgeFinset \ G.edgeFinset, α⟩
theorem marks (cut : ∀ i : I, Cut (T i) (A i) (P i)) (i : I) (b : Bool) :
    ((spec T A P J R G W α)).src i b ⊆ univ \ A i:= by
  by_cases hi : i ∈ J
  · cases b
    · simp only [spec, if_pos hi, Bool.false_eq_true, if_false]
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, (cut i).2 v hv |>.1⟩
    · simp [spec,hi]
  · simp [spec,hi]
variable (s : State (fun i : I => i.val) n)
theorem readings {a : ℕ} (ok : Good (spec T A P J R G W α) s) (past : s.past = active I L)
    (jl : ∀ i ∈ J, i.val ∉ L)
    (sizes : ∀ i ∈ J, (((fun i : I => tags (A i) (P i) (s.map i))) i).card = 100000*a ∧ 1000*(((fun i : I => core (A i) (s.map i))) i).card ≤ 485*n)
    (dev : ∀ b z, |Cap14.load (spec T A P J R G W α) s b z| ≤ α*n) :
    PairTest ((fun i : I => tags (A i) (P i) (s.map i))) J (α*n) ∧ PairTest ((fun i : I => core (A i) (s.map i))) J (α*n) ∧
    (∀ i, |((col ((fun i : I => tags (A i) (P i) (s.map i))) J i).card:ℝ) - 100000*a*J.card/n| ≤ α*n) ∧
    (∀ z, ((col ((fun i : I => core (A i) (s.map i))) J z).card:ℝ) ≤ J.card*(485/1000:ℝ)+α*n) ∧
    (∀ i ∈ J, ∀ z, ((out G.edgeFinset W z ∩ ((fun i : I => core (A i) (s.map i))) i).card:ℝ) ≤
      (out G.edgeFinset W z).card*((((fun i : I => core (A i) (s.map i))) i).card:ℝ)/n+α*n) ∧
    (∀ i ∈ J, ∀ z, ((((fun i : I => tags (A i) (P i) (s.map i))) i ∩ near G.edgeFinset z).card:ℝ) ≤
      (near G.edgeFinset z).card*((((fun i : I => tags (A i) (P i) (s.map i))) i).card:ℝ)/n+α*n):= by
  have sub : J ⊆ s.past:= fun i hi => by simpa [past,active] using jl i hi
  have ex (i) (hi : i ∈ J) : img (spec T A P J R G W α) s i false = ((fun i : I => tags (A i) (P i) (s.map i))) i:= by
    simp [img,spec,hi,tags,image_image,Function.comp_def]
  have ey (i) (hi : i ∈ J) : img (spec T A P J R G W α) s i true = ((fun i : I => core (A i) (s.map i))) i:= by simp [img,spec,hi,core]
  have nil (b) (i) (hi : i ∉ J) : img (spec T A P J R G W α) s i b = ∅ := by simp [img,spec,hi]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj ne
    simpa only [show ((spec T A P J R G W α)).α = α from rfl,Cap14.cross,ex i hi,ex j hj] using ok.pairs i (sub hi) j (sub hj) ne false
  · intro i hi j hj ne
    simpa only [show ((spec T A P J R G W α)).α = α from rfl,Cap14.cross,ey i hi,ey j hj] using ok.pairs i (sub hi) j (sub hj) ne true
  · intro z
    have h:= dev false z
    unfold Cap14.load at h
    rw [column _ _ sub _ ((fun i : I => tags (A i) (P i) (s.map i))) ex (nil false) z] at h
    have e : ∑ i ∈ J, ((((fun i : I => tags (A i) (P i) (s.map i))) i).card:ℝ) = 100000*a*J.card:= by
      rw [sum_congr rfl (fun i hi => congrArg Nat.cast (sizes i hi).1)]
      simp [mul_comm]
    rwa [e] at h
  · intro z
    have h:= dev true z
    unfold Cap14.load at h
    rw [column _ _ sub _ ((fun i : I => core (A i) (s.map i))) ey (nil true) z] at h
    have hp : (0:ℝ) < n:= by exact_mod_cast (Nat.zero_le z.val).trans_lt z.isLt
    have e : (∑ i ∈ J, ((((fun i : I => core (A i) (s.map i))) i).card:ℝ))/n ≤ J.card*(485/1000:ℝ):= by
      apply (div_le_iff₀ hp).mpr
      calc
        _ ≤ ∑ _i ∈ J, (485/1000:ℝ)*n:= by
          apply sum_le_sum
          intro i hi
          have hh : (1000:ℝ)*(((fun i : I => core (A i) (s.map i))) i).card ≤ 485*n:= by exact_mod_cast (sizes i hi).2
          linarith
        _ = _:= by rw [sum_const,nsmul_eq_mul,mul_assoc]
    exact le_trans (sub_le_iff_le_add.mp (abs_le.mp h).2)
      (by rw [add_comm]; exact add_le_add_left e _)
  · intro i hi z
    have h:= ok.fixed i (sub hi) true z
    rw [ey i hi] at h
    rw [inter_comm,mul_comm ((out G.edgeFinset W z).card:ℝ)]
    exact h
  · intro i hi z
    have h:= ok.fixed i (sub hi) false z
    rw [ex i hi] at h
    rw [mul_comm ((near G.edgeFinset z).card:ℝ)]
    exact h
theorem uncovered (ok : Good (spec T A P J R G W α) s) (past : s.past = active I L)
    (res : G.edgeFinset ⊆ R.edgeFinset) (z : E n) :
    z ∈ G.edgeFinset ∪ free (spec T A P J R G W α) s ↔ z ∈ R.edgeSet ∧
      ∀ i : I, i.val ∉ L → z ∉ body (T i) (A i) (s.map i):= by
  have avoid (hz : z ∈ G.edgeFinset) (i : I) (hi : i.val ∉ L)
      (hb : z ∈ body (T i) (A i) (s.map i)) : False:= by
    have hs : i ∈ s.past:= by simpa [past,active] using hi
    have he : z ∈ block (spec T A P J R G W α) s i:= mem_edges.mpr hb
    exact (mem_sdiff.mp (ok.sub i hs he)).2 hz
  rw [mem_union]
  constructor
  · rintro (h|h)
    · exact ⟨SimpleGraph.mem_edgeFinset.mp (res h),avoid h⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    refine ⟨SimpleGraph.mem_edgeFinset.mp (mem_sdiff.mp h₁).1,fun i hi hb => h₂ ?_⟩
    exact mem_biUnion.mpr ⟨i,by simpa [past,active] using hi,mem_edges.mpr hb⟩
  · rintro ⟨hr,h⟩
    by_cases hg : z ∈ G.edgeFinset
    · exact Or.inl hg
    refine Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hr,hg⟩,?_⟩)
    intro hb
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hb
    exact h i (by simpa [past,active] using hi) (mem_edges.mp he)
theorem initialDensity {p h lam D : ℝ} (hn : 2 ≤ (n:ℝ)) (hh : h ≤ 1)
    (hl : 0 ≤ lam) (big : 3 ≤ lam*n)
    (eq : (p-D)*n*(n-1) = 2*(G.edgeFinset.card:ℝ))
    (bounds : |2*(G.edgeFinset.card:ℝ)-h*n^2| ≤ lam*n^2) (pos : 0 ≤ h) :
    |D-(p-h)| ≤ 3*lam:= by
  have hp : 0 < (n:ℝ):= by linarith
  have hq : 0 < (n:ℝ)-1:= by linarith
  rw [← eq,abs_le] at bounds
  have aux : lam*n+h ≤ 3*lam*(n-1):= by nlinarith
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ (mul_pos hp hq) <;>
    linarith [mul_le_mul_of_nonneg_right aux hp.le,mul_nonneg pos hp.le]
theorem outerMargin {d : ℕ} {τ B : ℝ} (hd : 3 ≤ d) (ht : 0 < τ) (hn : 0 < (n:ℝ)) :
    let ξ:= τ*Real.exp (-B)/10
    let ζ:= ξ/(4*d)
    0 < ζ ∧ 2*d*(ζ*n) ≤ ξ*n ∧ Real.exp B*((ξ*n+2*d*(ζ*n))/n+ξ) = τ/4:= by
  intro ξ ζ
  have hd' : 0 < (d:ℝ):= by exact_mod_cast (by omega : 0 < d)
  have hx : 0 < ξ:= by unfold ξ; positivity
  have he : 2*d*(ζ*n) = ξ*n/2:= by unfold ζ; field_simp; ring
  rw [he]
  refine ⟨by unfold ζ; positivity,half_le_self (by positivity),?_⟩
  unfold ξ
  rw [Real.exp_neg]
  field_simp
  <;> ring
theorem windowExact (d K t : ℕ) (β ε σ : ℝ) (hn : 0 < (n:ℝ))
    (hk : 0 < K) (hb : 0 < β) :
    let C:= 2/β
    let H:= (((d+1)^(2*t):ℕ):ℝ)
    let L:= ((1+d*K:ℕ):ℝ)
    window n d K β ε σ t = Real.exp (3*C)*(σ+3*(C*ε/2+C*H/(2*K*β^2))) +
      3*Real.exp (3*C)*(L^2*C^2+C*H/β^2)/n:= by
  dsimp only [window]
  field_simp
  <;> ring
theorem feeExact (d K : ℕ) (β f : ℝ) :
    let C:= 2/β
    let L:= ((1+d*K:ℕ):ℝ)
    fee n d K β f = 16*f/β+4*max (2*C*(2*C)) (1/β)/K+8*d*f +
      (16*L*C^2/β+((d:ℝ)+1)^2*(max (2*C*(2*C)) 1+1)+4)/n + 4/(β*(n-1)):= by
  dsimp only [fee,tailE,tailG]
  ring
theorem slack {b c : ℕ} {c₀ ν : ℝ} (hn : 0 < (n:ℝ)) (hc : 0 < c₀)
    (lower : c₀*n ≤ c) (gap : 2*(b:ℝ)+(b:ℝ)/c₀+1 < ν*n) :
    2*b+(n*b)/c < ⌊ν*n⌋₊ := by
  let q:= n*b/c
  have hq : (q:ℝ)*c ≤ (n:ℝ)*b:= by exact_mod_cast Nat.div_mul_le_self (n*b) c
  have h : (q:ℝ) ≤ b/c₀:= by
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ hn
    rw [mul_assoc,mul_comm (b:ℝ)]
    exact (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg q)).trans hq
  have res : (2:ℝ)*b+q < (⌊ν*n⌋₊:ℝ):= by linarith [Nat.lt_floor_add_one (ν*n)]
  exact_mod_cast res
open Filter Topology
theorem absorb (A B C a : ℝ) (h : A < a) :
    ∀ᶠ m : ℕ in atTop, A+B/(m:ℝ)+C/((m:ℝ)-1) < a:= by
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop:= tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun m : ℕ => (m:ℝ)-1) atTop atTop:= by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [tendsto_atTop.1 hn (z+1)] with m hm
    linarith
  have ht : Tendsto (fun m : ℕ => A+B/(m:ℝ)+C/((m:ℝ)-1)) atTop (𝓝 (A+0+0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn)).add
      (tendsto_const_nhds.div_atTop hm)
  exact ht.eventually (gt_mem_nhds (by simpa using h))
theorem tailRoom (b₀ c₀ ν : ℝ) (hb : 0 ≤ b₀) (hc : 0 < c₀)
    (gap : 2*b₀+b₀/c₀ < ν) :
    ∀ᶠ m : ℕ in atTop, 2*⌈b₀*m⌉₊+(m*⌈b₀*m⌉₊)/⌈c₀*m⌉₊ < ⌊ν*m⌋₊ := by
  filter_upwards [absorb _ (3+1/c₀) 0 _ gap, eventually_gt_atTop (0:ℕ)] with m hm hpos
  have hp : 0 < (m:ℝ):= by exact_mod_cast hpos
  apply slack hp hc (Nat.le_ceil _)
  simp only [zero_div,add_zero] at hm
  have e:= (div_lt_iff₀ hp).mp (show (3+1/c₀)/(m:ℝ) < ν-(2*b₀+b₀/c₀) by linarith)
  have h:= Nat.ceil_lt_add_one (mul_nonneg hb hp.le)
  have h' := div_lt_div_of_pos_right h hc
  simp only [div_eq_mul_inv] at e h' ⊢
  linarith
theorem uniformPrice (d K t : ℕ) (β ε σ f M w b : ℝ) (hk : 0 < K) (hb : 0 < β)
    (hw : Real.exp (3*(2/β))*(σ+3*((2/β)*ε/2+(2/β)*(((d+1)^(2*t):ℕ):ℝ)/(2*K*β^2))) < w)
    (hf : M*(Real.exp (3*(2/β))*(σ+3*((2/β)*ε/2+(2/β)*(((d+1)^(2*t):ℕ):ℝ)/(2*K*β^2)))) +
      (16*f/β+4*max (2*(2/β)*(2*(2/β))) (1/β)/K+8*d*f) < b) :
    ∀ᶠ m : ℕ in atTop, window m d K β ε σ t < w ∧
      M*window m d K β ε σ t + fee m d K β f < b:= by
  let C:= 2/β
  let H:= (((d+1)^(2*t):ℕ):ℝ)
  let L:= ((1+d*K:ℕ):ℝ)
  let B:= 3*Real.exp (3*C)*(L^2*C^2+C*H/β^2)
  let F:= 16*L*C^2/β+((d:ℝ)+1)^2*(max (2*C*(2*C)) 1+1)+4
  filter_upwards [absorb _ B 0 _ hw,absorb _ (M*B+F) (4/β) _ hf,
    eventually_gt_atTop (0:ℕ)] with m h₁ h₂ hm
  rw [windowExact d K t β ε σ (by exact_mod_cast hm) hk hb, feeExact]
  refine ⟨by simpa only [zero_div, add_zero] using h₁,?_⟩
  dsimp only [B,F,L,H,C] at h₂
  simp only [div_eq_mul_inv,mul_inv_rev] at h₂ ⊢
  linarith
end Cap15
end
open Finset Filter Topology Cap04 Cap08 Cap09 Cap12 Cap13 Cap14 Cap15
open scoped Classical
noncomputable section
namespace Cap16
theorem precision (A P w b : ℝ) (hw : 0 < w) (hb : 0 < b) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧ A*u < w ∧ P*u < b:= by
  have h : ∀ᶠ m : ℕ in atTop, 2 < (m:ℝ) ∧ A/m < w ∧ P/m < b:= by
    filter_upwards [absorb 0 A 0 w hw,absorb 0 P 0 b hb,eventually_gt_atTop (2:ℕ)]
      with m ha hp hm
    exact ⟨by exact_mod_cast hm,by simpa using ha,by simpa using hp⟩
  obtain ⟨m,hm,ha,hp⟩ := h.exists
  have h0 : 0 < (m:ℝ):= by linarith
  exact ⟨1/m,by positivity,one_div_le_one_div_of_le (by norm_num) hm.le,
    by simpa [div_eq_mul_inv] using ha,by simpa [div_eq_mul_inv] using hp⟩
theorem mixing {β u : ℝ} (hb : 0 < β) (top : 2*β ≤ 1) (hu : 0 < u) :
    ∃ t : ℕ, (1-2*β^2*β/2)^t*(1/β^2) ≤ u:= by
  have h1 : β^3 ≤ 1:= pow_le_one₀ hb.le (by linarith)
  have hn : 0 ≤ 1-2*β^2*β/2:= by linarith
  have hl : 1-2*β^2*β/2 < 1:= by linarith [pow_pos hb 3]
  obtain ⟨t,ht⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hn hl).eventually
    (gt_mem_nhds (show 0 < u*β^2 by positivity))).exists
  refine ⟨t,?_⟩
  rw [← mul_div_assoc,mul_one]
  exact (div_le_iff₀ (by positivity)).mpr (le_of_lt ht)
theorem choosePrice (d : ℕ) (β M w b : ℝ) (hb : 0 < β) (top : 2*β ≤ 1)
    (hw : 0 < w) (hpos : 0 < b) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧ ∃ t K : ℕ, 0 < K ∧
      (1-2*β^2*β/2)^t*(1/β^2) ≤ u ∧
      ∀ᶠ n : ℕ in atTop, window n d K β u u t < w ∧
        M*window n d K β u u t + fee n d K β u < b:= by
  let C:= 2/β
  let A:= Real.exp (3*C)*(1+3*C/2)
  let P:= M*A+16/β+8*d
  obtain ⟨u,hu,small,ha,hp⟩ := precision A P w b hw hpos
  obtain ⟨t,dec⟩ := mixing hb top hu
  let H:= (((d+1)^(2*t):ℕ):ℝ)
  let B:= 3*Real.exp (3*C)*C*H/(2*β^2)
  let Q:= M*B+4*max (2*C*(2*C)) (1/β)
  have h : ∀ᶠ K : ℕ in atTop, 0 < K ∧ A*u+B/K < w ∧ P*u+Q/K < b:= by
    filter_upwards [absorb _ B 0 _ ha,absorb _ Q 0 _ hp,eventually_gt_atTop (0:ℕ)]
      with K hk hq h0
    exact ⟨h0,by simpa using hk,by simpa using hq⟩
  obtain ⟨K,hk,hw',hf⟩ := h.exists
  refine ⟨u,hu,small,t,K,hk,dec,uniformPrice d K t β u u u M w b hk hb ?_ ?_⟩
  · apply lt_of_eq_of_lt _ hw'
    dsimp only [A,B,C,H]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · apply lt_of_eq_of_lt _ hf
    dsimp only [P,Q,A,B,C,H]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
theorem eventuallyLarge (A B : ℝ) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A < B*n:= by
  filter_upwards [absorb 0 A 0 B hb,eventually_gt_atTop (0:ℕ)] with n h hn
  exact (div_lt_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp (by simpa using h)
def Packed (n d : ℕ) (β α ξ : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {k : ι → ℕ} (S : Spec k n) (U : Finset ι),
  S.α = α → (∀ i, (S.graph i).IsTree) → (∀ i, (S.graph i).maxDegree ≤ d) →
  (∀ i, ∃ P, Cap03.Cut (S.graph i) (S.cut i) P) →
  (∀ i b, S.src i b ⊆ univ \ S.cut i) → (∀ i, 2*k i ≤ n) →
  (∀ x, s(x,x) ∉ S.host) → Fintype.card ι ≤ n →
  (∀ V ⊆ U, 2*β ≤ Cap14.density S V) →
  (∀ j, |errorVec S.host (Cap14.density S ∅) (fun _ _ => 0) j| ≤ ξ*n) →
  ∃ s : State k n, (Good S s ∧ s.past = U) ∧
    ∀ j, |errorVec (free S s) (Cap14.density S U) (Cap14.load S s) j| ≤ α*n
theorem packLarge (d : ℕ) (hd : 3 ≤ d) (β α : ℝ) (hb : 0 < β)
    (top : 2*β ≤ 1) (ha : 0 < α) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, Packed n d β α ξ:= by
  let w:= min α (2*β^2)/2
  have hw : 0 < w:= by unfold w; positivity
  let M:= 4*coef d β+4/3
  let B:= M*growth β
  have hB : 0 ≤ B:= by unfold B M coef growth; positivity
  obtain ⟨τ,ht,_,htα,htw⟩ := precision 1 (1+growth β) α w ha hw
  rw [one_mul] at htα
  let ξ:= τ*Real.exp (-B)/10
  let ζ:= ξ/(4*d)
  have hd' : 0 < (d:ℝ):= by exact_mod_cast (by omega : 0 < d)
  have hx : 0 < ξ:= by unfold ξ; positivity
  have hz : 0 < ζ:= by unfold ζ; positivity
  obtain ⟨u,hu,small,t,K,hk,dec,prices⟩ := choosePrice d β M w ξ hb top hw hx
  refine ⟨ξ,hx,?_⟩
  filter_upwards [prices, eventually_gt_atTop (2*(1+d*K)),
    eventuallyLarge (2*(2/β)*((1+d*K:ℕ):ℝ)^2) 1 one_pos,
    eventuallyLarge 2 (β^2) (by positivity),
    eventuallyLarge (2+2*β) (2*β) (by positivity),
    eventuallyLarge (2*6*6^3*(width d K)^6) (u*u^6) (by positivity),
    eventuallyLarge (3*12^3) (ζ^6) (by positivity)] with n price large room fl lg big extBig
  have hn : 0 < n:= by omega
  have hn' : 0 < (n:ℝ):= by exact_mod_cast hn
  obtain ⟨_,h0,hm⟩ := outerMargin (B:= B) hd ht hn'
  intro ι inst k S U eq tree deg cut mark half simple num low init
  obtain ⟨H,empty,last,sub,ord⟩ := enumeration U
  have size : U.card ≤ n:= (card_le_univ _).trans num
  have margin : Real.exp B*((ξ*n+2*d*(ζ*n))/n+ξ) ≤ τ:= hm.trans_le (by linarith)
  have step : ∀ j < U.card, ∀ F : Finset (E n), (F.card:ℝ) = Cap14.count S (H j) →
      ∀ η : ℝ, 0 ≤ η → η ≤ τ → ∀ {r m : ℕ} {p : ℕ → ℕ},
      2*r ≤ n → 0 < r → (m-1)*K < r → ∀ a : Calendar p d K (range r) m,
        Bounds S a F (Cap14.density S (H j)) η ξ B:= by
    intro j _ F card η he ht' r m p half' _ sz a
    have hD:= low _ (sub j)
    have hh : 0 ≤ (n:ℝ)-1:= by
      have : (1:ℝ) ≤ n:= by exact_mod_cast hn
      linarith
    have hw1 : 2*w ≤ α:= by unfold w; linarith [min_le_left α (2*β^2)]
    have hw2 : 2*w ≤ 2*β^2:= by unfold w; linarith [min_le_right α (2*β^2)]
    exact sufficient S a F β u u _ η τ u ξ B t half' hk sz hb hu.le hu he ht'
      large (by linarith) (by linarith) dec (by rw [card]; rfl) hD top
      (by linarith [mul_le_mul_of_nonneg_right hD hh]) hu.le small big.le
      (by rw [eq]; linarith [price.1]) (by linarith [price.1]) price.2.le le_rfl
  obtain ⟨s,ok,dev⟩ := packing S U.card d K H empty ord tree deg cut mark half hd hk
    simple num ⟨0,hn⟩ ζ (ξ*n) ξ B τ hz.le hn' size extBig h0 hx.le hB margin init step
  rw [last] at ok dev
  exact ⟨s,ok,fun j => (dev j).trans (mul_le_mul_of_nonneg_right htα.le hn'.le)⟩
variable {n d a : ℕ} {I L : Finset ℕ}
theorem chooseTwo (hn : 1 ≤ n) : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2:= by
  have h : n*(n-1) = 2*(n.choose 2):= by
    have t:= Nat.descFactorial_eq_factorial_mul_choose n 2
    rw [Nat.mul_comm]; simpa [Nat.descFactorial_succ,Nat.factorial] using t
  have eq : (n:ℝ)*((n:ℝ)-1) = 2*(n.choose 2:ℝ):= by
    rw [← Nat.cast_one (R:= ℝ),← Nat.cast_sub hn]
    exact_mod_cast h
  linarith
theorem accounting (S : Spec (fun i : I => i.val) n) (J : Finset I)
    (li : L ⊆ I) (jl : ∀ i ∈ J, i.val ∉ L)
    (sz : ∀ i ∈ J, (S.cut i).card = 100000*a)
    (nil : ∀ i ∉ J, S.cut i = ∅)
    (room : ∀ i : I, (S.cut i).card ≤ i.val-1)
    (G : ℝ) (total : ∑ k ∈ I, ((k-1:ℕ):ℝ) = S.host.card + G) :
    Cap14.count S (active I L) + G =
      100000*(a:ℝ)*J.card + ∑ k ∈ L, ((k-1:ℕ):ℝ):= by
  have eq : (active I L).image Subtype.val = I \ L:= by
    ext k
    simp only [mem_image,active,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact Finset.mem_sdiff.mpr ⟨i.property,hi⟩
    · intro h
      obtain ⟨hi,hl⟩ := Finset.mem_sdiff.mp h
      exact ⟨⟨k,hi⟩,hl,rfl⟩
  have sub : J ⊆ active I L:= fun i hi => by simpa [active] using jl i hi
  have leaves : ∑ i ∈ active I L, ((S.cut i).card:ℝ) = 100000*(a:ℝ)*J.card:= by
    rw [← sum_subset sub (fun i _ hi => by simp [nil i hi])]
    rw [sum_congr rfl (fun i hi => congrArg Nat.cast (sz i hi))]
    simp [mul_comm]
  have all:= sum_sdiff li (f:= fun k => ((k-1:ℕ):ℝ))
  rw [← eq,sum_image (fun _ _ _ _ h => Subtype.ext h),total] at all
  have cast (i : I) : (Cap14.cost S i:ℝ) = ((i.val-1:ℕ):ℝ) - (S.cut i).card :=
    Nat.cast_sub (room i)
  simp only [Cap14.count,cast,sum_sub_distrib,leaves]
  linarith
theorem densityRange {ι : Type} {k : ι → ℕ} (S : Spec k n) (U : Finset ι)
    (ν lam G M E₀ x : ℝ) (hn : 100 ≤ n) (hv : 0 ≤ ν) (big : 2000000 ≤ ν*n)
    (hm : 6250*x*n^2-200000*n ≤ 2*M) (hm' : 2*M ≤ 6250*x*n^2+6250*n)
    (he : ν*n^2/5 ≤ E₀) (he' : 2*E₀ ≤ ν*n^2)
    (hg : |2*G-6250*x*n^2| ≤ lam*n^2) (hl : 10*lam ≤ ν)
    (eq : Cap14.count S U + G = M + E₀) :
    (∀ V ⊆ U, 2*(ν/10) ≤ Cap14.density S V) ∧
    2*Cap14.count S U ≤ (ν+lam)*n^2 + 6250*n:= by
  have hp : 0 < (n:ℝ):= by exact_mod_cast (show 0 < n by omega)
  rw [abs_le] at hg
  constructor
  · intro V h
    have mono : Cap14.count S U ≤ Cap14.count S V :=
      sub_le_sub_left (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Nat.cast_nonneg _)) _
    rw [Cap14.density,← chooseTwo (by omega),show 2*(ν/10) = ν/5 by ring]
    apply Cap07.densityFloor (by omega) hv
    linarith only [mono,eq,hm,he,hg.2,mul_le_mul_of_nonneg_right big hp.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ))]
  · linarith
theorem hostVolume (G : SimpleGraph (Fin n)) {h lam : ℝ}
    (deg : ∀ i, |(G.degree i:ℝ)-h*n| < lam*n) :
    |2*(G.edgeFinset.card:ℝ)-h*n^2| ≤ lam*n^2:= by
  have hsum : ∑ i, (G.degree i:ℝ) = 2*(G.edgeFinset.card:ℝ):= by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have q:= (abs_sum_le_sum_abs (fun i => (G.degree i:ℝ)-h*n) univ).trans
    (sum_le_sum (fun i _ => (deg i).le))
  rw [sum_sub_distrib,hsum,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at q
  rw [show h*n^2 = (n:ℝ)*(h*n) by ring,show lam*n^2 = (n:ℝ)*(lam*n) by ring]
  exact q
theorem initial (R G : SimpleGraph (Fin n)) (p h lam ξ : ℝ)
    (res : G.edgeFinset ⊆ R.edgeFinset) (hn : 2 ≤ n)
    (pe : p = (R.edgeFinset.card:ℝ)/(n.choose 2:ℝ)) (pt : p ≤ 1)
    (hh : 0 ≤ h) (hp : h ≤ p) (hl : 0 ≤ lam) (large : 3 ≤ lam*n)
    (tiny : 7*lam ≤ ξ) (vol : |2*(G.edgeFinset.card:ℝ)-h*n^2| ≤ lam*n^2)
    (dg : ∀ i, |((near (R.edgeFinset \ G.edgeFinset) i).card:ℝ)-(p-h)*n| < lam*n)
    (co : ∀ i j, i ≠ j →
      |((near (R.edgeFinset \ G.edgeFinset) i ∩ near (R.edgeFinset \ G.edgeFinset) j).card:ℝ)-
        (p-h)^2*n| < lam*n) :
    let F:= R.edgeFinset \ G.edgeFinset
    ∀ j, |errorVec F (F.card/((n:ℝ)*(n-1)/2)) (fun _ _ => 0) j| ≤ ξ*n:= by
  intro F
  let D:= (F.card:ℝ)/((n:ℝ)*(n-1)/2)
  have hn' : (2:ℝ) ≤ n:= by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ):= by linarith
  have h1 : 0 < (n:ℝ)-1:= by linarith
  have card : (F.card:ℝ)+G.edgeFinset.card = R.edgeFinset.card:= by
    exact_mod_cast card_sdiff_add_card_eq_card res
  have e : (p-D)*n*(n-1) = 2*(G.edgeFinset.card:ℝ):= by
    rw [pe,chooseTwo (by omega)]
    unfold D
    field_simp
    <;> linarith
  have low : 0 ≤ D:= by unfold D; positivity
  have high : D ≤ p:= by
    rw [pe,chooseTwo (by omega)]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:= ℝ) G.edgeFinset.card])
      (by positivity)
  have err:= initialDensity G hn' (hp.trans pt) hl large e vol hh
  have err2 : |D^2-(p-h)^2| ≤ 6*lam:= by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ D+(p-h) by linarith)]
    linarith [err,mul_le_mul_of_nonneg_left (show D+(p-h) ≤ 2 by linarith) (abs_nonneg (D-(p-h)))]
  have bound (z y v : ℝ) (hzy : |z-y*n| < lam*n) (hv : |v-y| ≤ 6*lam) :
      |z-v*n| ≤ ξ*n:= by
    rw [abs_lt] at hzy
    rw [abs_le] at hv ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_right tiny hn0.le,
      mul_le_mul_of_nonneg_right hv.1 hn0.le,mul_le_mul_of_nonneg_right hv.2 hn0.le]
  rintro (⟨i,j⟩|⟨b,i⟩)
  · rw [errorVec]
    by_cases ij : i = j
    · subst j
      rw [if_pos rfl,Cap07.Draw.common,inter_self]
      exact bound _ _ D (dg i) (by linarith)
    · rw [if_neg ij]
      exact bound _ _ (D^2) (co i j ij) err2
  · rw [errorVec,abs_zero]
    exact mul_nonneg (by linarith) hn0.le
open Cap03 Cap06
structure Reserve (n d a : ℕ) (x ν α lam ξ : ℝ) (b c w r e s : ℕ) : Prop where
  hn : 1600 ≤ n
  huge : scale d ^ 2 ≤ n
  small : ⌊ν*n⌋₊ ≤ n/100
  big : 2000000 ≤ ν*n
  hv : 0 ≤ ν
  hx : 0 < x
  ha : a = ⌊x*n⌋₊+1
  hl : 0 < lam
  large : 3 ≤ lam*n
  tiny : 7*lam ≤ ξ
  tl : 10*lam ≤ ν
  ta : 1000*α ≤ ν
  pa : 0 < α
  split : 36*24^3*64/lam^6 < (n:ℝ)
  xs : 200000000*(6250*x+lam) ≤ 1
  lx : lam ≤ x
  path : lam ≤ (6250*x)^2/10000000000
  pathSize : 1 ≤ (6250*x)^2/10000000000*n
  st : s = ⌈(6250*x)^2/10000000000*n⌉₊
  hs : 2*ν*n ≤ s
  err : 100000*(α*n) ≤ n
  errA : 2000*(α*n) ≤ a
  errS : α*n+3125+100000*a/n+lam*n ≤ s
  err5 : α*n+3125+100000*a/n+3125 ≤ 5*a
  sa : 1000*s ≤ a
  es : e ≤ s
  pair : 2*((↑(n/32:ℕ):ℝ)*(n+↑(n/32:ℕ)*(α*n))) ≤ b*(a:ℝ)^2
  pc : 0 < c
  tail : 2*b+(n*b)/c < ⌊ν*n⌋₊
  degree : (↑(r+b+w):ℝ) ≤ (6250*x-lam)*n
  codeg : (↑(w+2*e+2*b):ℝ) ≤ ((6250*x)^2-lam)*n
  er : 2*e < r
  gap : 2*(lam*n) + 6250*x*n/8 + ↑(r+b) ≤ 6250*x*n/2
  space : (n:ℝ)*(n+n*(3*(lam*n))) ≤ b*(6250*x*n/8)^2
  le : ⌊ν*n⌋₊*d ≤ e
  br : b*d+b+e+1 < r
  cw : c*(4*d^3) < w
  wk : w ≤ (n+3)/4
set_option maxHeartbeats 3200000 in
theorem assemble {x ν α lam ξ p : ℝ} {b c w r e s : ℕ}
    (R : SimpleGraph (Fin n)) (T : (k : ℕ) → SimpleGraph (Fin k))
    (sub : I ⊆ Icc ((n+3)/4) (n/2)) (many : n/20 ≤ I.card)
    (tot : ∑ k ∈ I, (k-1) = R.edgeFinset.card)
    (pe : p = (R.edgeFinset.card:ℝ)/(n.choose 2:ℝ)) (lo : 1/40 ≤ p) (hi : p ≤ 1/10)
    (deg : ∀ v, |(R.degree v:ℝ)-p*n| ≤ lam*n/2)
    (co : ∀ i j, i ≠ j → |((Cap05.cell R i j).card:ℝ)-p^2*n| ≤ lam*n/2)
    (trees : ∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
      n/210 ≤ (univ.filter fun v => (T k).degree v = 1).card)
    (hd : 3 ≤ d) (defa : a = n / scale d + 1)
    (q : Reserve n d a x ν α lam ξ b c w r e s) (pack : Packed n d (ν/10) α ξ) :
    Cap05.Tested a d R I T:= by
  have hn:= q.hn
  have pn : 0 < (n:ℝ):= by exact_mod_cast (by omega : 0 < n)
  have hx:= q.hx
  have hl:= q.hl
  have hp : 6250*x ≤ p:= by linarith only [q.xs,hl,lo]
  have ax : x*n ≤ a:= by rw [q.ha,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have xa : (a:ℝ) ≤ x*n+1:= by
    rw [q.ha,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  obtain ⟨G,D,W,res,tr,dw,dg,cg⟩ := splitHost R (by linarith only [lo] : 0 < p)
    (by positivity) hp q.hl pn q.split deg co
  obtain ⟨J,L,A,P,hj,li,ls,jl,nil,cut,sz,sizes⟩ := prune I T hn q.huge defa sub many
    (fun k h => (trees k h).2) _ q.small
  let S:= Cap15.spec T A P J R G W α
  let U:= active I L
  have bounds (i : I):= mem_Icc.mp (sub i.property)
  have half (i : I) : 2*i.val ≤ n:= by have:= bounds i; omega
  have room (i : I) : (S.cut i).card ≤ i.val-1:= by
    change (A i).card ≤ _
    by_cases h : i ∈ J
    · rw [(sz i h).1]
      have ha:= (Cap03.parameters (d:= d) q.huge)
      obtain ⟨a',_,_,_,h',eq⟩ := ha
      rw [← defa] at eq
      subst a'
      have low:= (bounds i).1
      have hh : 100000*a ≤ n/210:= (Nat.le_mul_of_pos_right (100000*a) (Nat.succ_pos d)).trans h'
      omega
    · simp [nil i h]
  have total : ∑ k ∈ I, ((k-1:ℕ):ℝ) = S.host.card + (G.edgeFinset.card:ℝ):= by
    rw [← Nat.cast_sum,tot,← Nat.cast_add]
    exact congrArg Nat.cast (card_sdiff_add_card_eq_card res).symm
  have vol:= hostVolume G (fun i => (dg i).1)
  have acc:= accounting S J li jl (fun i h => (sz i h).1) nil room _ total
  obtain ⟨hm,hm'⟩ := markBudget hx.le (by linarith only [hp,hi]) a J.card q.ha hj
  obtain ⟨he,he'⟩ := tailBudget (by omega : 100 ≤ n) (by linarith only [q.big] : 100 ≤ ν*n)
    L ls (fun k h => mem_Icc.mp (sub (li h)))
  obtain ⟨low,up⟩ := densityRange S U ν lam _ _ _ x (by omega) q.hv q.big
    hm hm' he he' vol q.tl acc
  have init:= initial R G p (6250*x) lam ξ res (by omega) pe (by linarith only [hi])
    (by positivity) hp hl.le q.large q.tiny vol (fun i => (dg i).2.1)
    (fun i j ne => (cg i j ne).2.1)
  have init' : ∀ j, |errorVec S.host (Cap14.density S ∅) (fun _ _ => 0) j| ≤ ξ*n:= by
    simp only [Cap14.density,Cap14.count,sum_empty,sub_zero]
    exact init
  have num : Fintype.card I ≤ n:= by
    rw [Fintype.card_coe]
    have h:= card_le_card sub
    rw [Nat.card_Icc] at h
    omega
  have simple (v : Fin n) : s(v,v) ∉ S.host:= by
    intro hv
    have hv' : s(v,v) ∈ R.edgeFinset:= (mem_sdiff.mp hv).1
    simpa using hv'
  have tree (i : I) : (S.graph i).IsTree:= (trees i i.property).1
  have cuts (i : I) : ∃ g, Cut (S.graph i) (S.cut i) g:= ⟨P i,cut i⟩
  obtain ⟨z,⟨ok,past⟩,dev⟩ := pack S U rfl tree (fun i => (trees i i.property).2.1)
    cuts (marks T A P J R G W α cut) half simple num low init'
  let Q:= Cap14.free S z
  have eq:= Cap14.count_eq S z ok tree cuts ⟨0,by omega⟩
  rw [past] at eq
  rw [eq] at up
  have residual:= residualDegree Q ν α lam (by omega) q.big q.tl q.ta up
    (fun i => by
      have hv:= dev (.inl (i,i))
      rw [errorVec,if_pos rfl,Cap14.density,eq,← chooseTwo (by omega)] at hv
      exact hv) s q.hs
  have mem (i : I) (h : i.val ∉ L) : i ∈ z.past:= by simpa [past,U,active] using h
  have card:= fun i hi => sizes z.map i hi (ok.inj i (mem i (jl i hi)))
  obtain ⟨pt,pc,xc,yc,fixC,fixX⟩ := readings T A P J L R G W α z ok past jl card
    (fun b i => dev (.inr (b,i)))
  obtain ⟨o1,o2,o3,o4⟩ := calibrate ax q.xs q.lx q.path q.pathSize
    (fun i => (dg i).1) (fun i => (dg i).2.2.1) (fun i => (dg i).2.2.2)
    (fun i j ne => (cg i j ne).2.2)
  rw [← q.st] at o4
  have pa:= q.pa
  refine ⟨A,P,z.map,J,L,G,Q,D,W,b,c,w,r,e,s,s,x,α,lam,li,jl,nil,cut,
    fun i h => ok.inj i (mem i h),?_,?_,uncovered T A P J L R G W α z ok past res,
    residual,by positivity,pt,pc,fun i h => (card i h).1.le,fun i h => (card i h).2,
    hj,ax,xa,q.err,q.errA,xc,yc,fixC,fixX,tr,dw,o1,o2,o3,o4,q.errS,q.err5,q.sa,q.es,
    by rw [hj]; exact q.pair,q.pc,by rw [ls]; exact q.tail,?_,?_,q.er,?_,by rw [ls]; exact q.le,
    q.br,q.cw,?_,fun k h => q.wk.trans (mem_Icc.mp (sub (li h))).1⟩
  · intro i h v hv
    exact SimpleGraph.mem_edgeFinset.mp (mem_sdiff.mp (ok.sub i (mem i h) (mem_edges.mpr hv))).1
  · intro i j h l lt
    apply Set.disjoint_left.mpr
    intro v vi vj
    exact Finset.disjoint_left.mp (ok.sep i (mem i h) j (mem j l)
      (fun eq => by subst j; omega)) (mem_edges.mpr vi) (mem_edges.mpr vj)
  · intro i
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast (show (↑(r+b+w):ℝ) ≤ G.degree i by linarith only [q.degree,(abs_lt.mp (dg i).1).1])
  · intro i j ne
    change _ < (Cap05.cell G i j).card
    exact_mod_cast (show (↑(w+2*e+2*b):ℝ) < (Cap05.cell G i j).card by
      linarith only [q.codeg,(abs_lt.mp (cg i j ne).1).1])
  · exact exceptions G (by omega) (by positivity : 0 ≤ 6250*x) (by linarith only [hp,hi])
      (by positivity : 0 ≤ lam*n) (fun i => (dg i).1.le)
      (fun i j ne => by linarith only [(abs_lt.mp (cg i j ne).1).2])
      (by positivity : 0 < 6250*x*n/8) q.gap q.space
  · intro k h
    exact ⟨(trees k (li h)).1,(trees k (li h)).2.1,by have:= (mem_Icc.mp (sub (li h))).2; omega⟩
theorem rounded {y : ℝ} (h : 1 ≤ y) :
    y ≤ (⌈y⌉₊:ℝ) ∧ (⌈y⌉₊:ℝ) ≤ 2*y:= by
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]⟩
theorem floorScale {m : ℕ} (hm : 0 < m) :
    n/m = ⌊(1/(m:ℝ))*n⌋₊ := by
  have pos : 0 < (m:ℝ):= by exact_mod_cast hm
  rw [one_div,inv_mul_eq_div]
  symm
  apply Nat.floor_eq_iff (by positivity : 0 ≤ (n:ℝ)/m) |>.2
  constructor
  · exact (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n m)
  · apply (div_lt_iff₀ pos).mpr
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hm
theorem cubic {x α lam B : ℝ} {b : ℕ}
    (hx : 0 < x) (ha : 1 ≤ α*n) (hl : lam ≤ α)
    (small : 10*α ≤ B*x^2) (hb : B*n ≤ b) (ax : x*n ≤ a) :
    2*((↑(n/32:ℕ):ℝ)*(n+↑(n/32:ℕ)*(α*n))) ≤ b*(a:ℝ)^2 ∧
    (n:ℝ)*(n+n*(3*(lam*n))) ≤ b*(6250*x*n/8)^2:= by
  have pn:= Nat.cast_nonneg (α:= ℝ) n
  have hi : (↑(n/32:ℕ):ℝ) ≤ n:= by exact_mod_cast Nat.div_le_self n 32
  have pa : 0 ≤ α*n:= by linarith
  have total : 10*α*(n:ℝ)^3 ≤ b*(x*n)^2:= by
    linarith only [mul_le_mul_of_nonneg_right small (pow_nonneg pn 3),
      mul_le_mul_of_nonneg_right hb (sq_nonneg (x*n))]
  have pay:= mul_le_mul_of_nonneg_right ha (sq_nonneg (n:ℝ))
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ax 2)
      (Nat.cast_nonneg b))
    have aux:= mul_le_mul hi (add_le_add_right (mul_le_mul_of_nonneg_right hi pa) (n:ℝ))
      (by positivity) pn
    linarith only [aux,pay,total,sq_nonneg (n:ℝ)]
  · have y : x*n ≤ 6250*x*n/8:= by linarith [mul_nonneg hx.le pn]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y 2)
      (Nat.cast_nonneg b))
    linarith only [total,pay,mul_le_mul_of_nonneg_right hl (pow_nonneg pn 3),sq_nonneg (n:ℝ)]
set_option maxHeartbeats 3200000 in
theorem reserve {x ν α lam ξ B C : ℝ}
    (hd : 3 ≤ d) (hn : 1600 ≤ n) (huge : scale d ^ 2 ≤ n)
    (hx : 0 < x) (tx : 10^13*x ≤ 1) (ha : a = ⌊x*n⌋₊+1)
    (hv : 0 < ν) (eq : 10*d*ν = (6250*x)^2/10000000000)
    (hc : 0 < C) (ec : C*(4*d^3) = (6250*x)^2/32)
    (hb : 0 < B) (bv : B ≤ ν)
    (pa : 0 < α) (av : 2000*α ≤ ν) (ab : 10*α ≤ B*x^2)
    (hl : 0 < lam) (la : lam ≤ α) (lx : 7*lam ≤ ξ)
    (large : 3 ≤ lam*n) (big : 2000000 ≤ ν*n)
    (split : 36*24^3*64/lam^6 < (n:ℝ))
    (bs : 1 ≤ B*n) (cs : 1 ≤ C*n)
    (tail : 2*⌈B*n⌉₊+(n*⌈B*n⌉₊)/⌈C*n⌉₊ < ⌊ν*n⌋₊) :
    ∃ b c w r e s, Reserve n d a x ν α lam ξ b c w r e s:= by
  have pn : 0 < (n:ℝ):= by exact_mod_cast (show 0 < n by omega)
  have hd' : (3:ℝ) ≤ d:= by exact_mod_cast hd
  let T:= (6250*x)^2/10000000000
  have et : 10*d*ν = T:= eq
  have ht : 30*ν ≤ T:= by linarith only [et,mul_le_mul_of_nonneg_right hd' hv.le]
  have ht' : 1000000*T ≤ x:= by
    unfold T
    linarith only [mul_le_mul_of_nonneg_right tx hx.le,hx]
  have small : 100*ν ≤ 1:= by linarith only [ht,ht',tx,hx]
  have htN:= mul_le_mul_of_nonneg_right ht pn.le
  have txN:= mul_le_mul_of_nonneg_right ht' pn.le
  have vn:= mul_le_mul_of_nonneg_right small pn.le
  have an:= mul_le_mul_of_nonneg_right av pn.le
  have ln:= mul_le_mul_of_nonneg_right la pn.le
  have bn:= mul_le_mul_of_nonneg_right bv pn.le
  have xn:= mul_le_mul_of_nonneg_right tx pn.le
  have z : (6250*x)^2*n ≤ 6250*x*n:= by
    have h : 6250*x ≤ 1:= by linarith
    have he : (6250*x)^2 ≤ 6250*x:= by nlinarith [mul_nonneg (show 0 ≤ 6250*x by positivity) (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right he pn.le
  have zn : (6250*x)^2*n = 10000000000*(T*n):= by unfold T; ring
  have ax : x*n ≤ a:= by rw [ha,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have xa : (a:ℝ) ≤ x*n+1:= by
    rw [ha,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have frac : 100000*(a:ℝ)/n ≤ 200000:= by
    apply (div_le_iff₀ pn).mpr
    linarith only [xa,xn,show (1600:ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨bl,bu⟩ := rounded bs
  obtain ⟨cl,cu⟩ := rounded cs
  obtain ⟨wl,wu⟩ := rounded (show 1 ≤ (6250*x)^2/8*n by linarith only [zn,htN,big])
  obtain ⟨rl,ru⟩ := rounded (show 1 ≤ 6250*x/8*n by linarith only [txN,htN,big])
  obtain ⟨el,eu⟩ := rounded (show 1 ≤ T/5*n by linarith only [htN,big])
  obtain ⟨sl,su⟩ := rounded (show 1 ≤ T*n by linarith only [htN,big])
  have floor:= Nat.floor_le (show 0 ≤ ν*n by positivity)
  have eqn:= congrArg (fun y : ℝ => y*n) et
  have vsmall : ⌊ν*n⌋₊ ≤ n/100:= by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    exact_mod_cast (show (⌊ν*n⌋₊:ℝ)*100 ≤ n by linarith only [floor,vn])
  obtain ⟨pair,space⟩ := cubic hx (by linarith only [large,ln]) la ab bl ax
  refine ⟨⌈B*n⌉₊,⌈C*n⌉₊,⌈(6250*x)^2/8*n⌉₊,⌈6250*x/8*n⌉₊,⌈T/5*n⌉₊,⌈T*n⌉₊,
    hn,huge,vsmall,big,hv.le,hx,ha,hl,large,lx,by linarith,by linarith,pa,split,
    by linarith only [tx,ht,ht',av,la,hx],by linarith only [ht,ht',av,la,hx],
    by change lam ≤ T; linarith only [ht,av,la,hv],
    by change 1 ≤ T*n; linarith only [htN,big],rfl,
    by linarith only [htN,sl,big],by linarith only [an,vn,pn],
    by linarith only [an,htN,txN,ax,big],by linarith only [an,ln,frac,sl,htN,big],
    by linarith only [an,frac,htN,txN,ax,big],?_,?_,pair,?_,tail,?_,?_,?_,?_,space,?_,?_,?_,?_⟩
  · exact_mod_cast (show 1000*(⌈T*n⌉₊:ℝ) ≤ a by linarith only [su,txN,ax,htN,big])
  · exact_mod_cast (show (⌈T/5*n⌉₊:ℝ) ≤ ⌈T*n⌉₊ by linarith only [eu,sl,htN,big])
  · exact_mod_cast (show (0:ℝ) < ⌈C*n⌉₊ by linarith only [cl,cs])
  · push_cast
    linarith only [ru,bu,wu,z,bn,htN,txN,ln,an,big]
  · push_cast
    linarith only [wu,eu,bu,bn,zn,htN,ln,an,big]
  · exact_mod_cast (show 2*(⌈T/5*n⌉₊:ℝ) < ⌈6250*x/8*n⌉₊ by linarith only [eu,rl,txN,htN,big])
  · push_cast
    linarith only [ru,bu,bn,htN,txN,ln,an,big]
  · exact_mod_cast (show (⌊ν*n⌋₊:ℝ)*d ≤ ⌈T/5*n⌉₊ by
      linarith only [mul_le_mul_of_nonneg_right floor (Nat.cast_nonneg d),el,eqn,htN,big])
  · have h:= mul_le_mul_of_nonneg_right (bu.trans (mul_le_mul_of_nonneg_left bn (by norm_num : (0:ℝ) ≤ 2))) (Nat.cast_nonneg d)
    exact_mod_cast (show (⌈B*n⌉₊:ℝ)*d+⌈B*n⌉₊+⌈T/5*n⌉₊+1 < ⌈6250*x/8*n⌉₊ by
      linarith only [h,bu,bn,eqn,eu,rl,txN,htN,big])
  · have h:= mul_le_mul_of_nonneg_right cu (show (0:ℝ) ≤ 4*(d:ℝ)^3 by positivity)
    exact_mod_cast (show (⌈C*n⌉₊:ℝ)*(4*(d:ℝ)^3) < ⌈(6250*x)^2/8*n⌉₊ by
      linarith only [h,congrArg (fun y : ℝ => y*n) ec,wl,zn,htN,big])
  · have h : ⌈(6250*x)^2/8*n⌉₊*4 ≤ n:= by
      exact_mod_cast (show (⌈(6250*x)^2/8*n⌉₊:ℝ)*4 ≤ n by linarith only [wu,z,xn,pn])
    omega
set_option maxHeartbeats 2400000 in
theorem tested : Cap05.TestedPacking:= by
  intro d hd
  let x:= 1/(scale d:ℝ)
  have hscale : 10^13 ≤ scale d:= by unfold scale; omega
  have hm : 0 < scale d:= by omega
  have hx : 0 < x:= by unfold x; positivity
  have tx : 10^13*x ≤ 1:= by
    unfold x
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hscale
  have hd' : (3:ℝ) ≤ d:= by exact_mod_cast hd
  have pd : 0 < (d:ℝ):= by linarith
  let ν:= (6250*x)^2/10000000000/(10*d)
  let C:= (6250*x)^2/32/(4*(d:ℝ)^3)
  have hv : 0 < ν:= by unfold ν; positivity
  have hc : 0 < C:= by unfold C; positivity
  have eq : 10*d*ν = (6250*x)^2/10000000000:= by unfold ν; field_simp
  have ec : C*(4*d^3) = (6250*x)^2/32:= by unfold C; field_simp
  have top : 2*(ν/10) ≤ 1:= by
    have h:= mul_le_mul_of_nonneg_right hd' hv.le
    have h' := mul_le_mul_of_nonneg_right tx hx.le
    linarith
  obtain ⟨B,hb,_,gap,bv⟩ := precision (2+1/C) 1 ν ν hv hv
  rw [one_mul] at bv
  have gap' : 2*B+B/C < ν:= by
    apply lt_of_eq_of_lt _ gap
    ring
  obtain ⟨α,pa,_,av,ab⟩ := precision 2000 10 ν (B*x^2) hv (by positivity)
  obtain ⟨ξ,hξ,pack⟩ := packLarge d hd (ν/10) α (by positivity) top pa
  obtain ⟨lam,hl,_,la,lx⟩ := precision 1 7 α ξ pa hξ
  rw [one_mul] at la
  have ev : ∀ᶠ n : ℕ in atTop, Packed n d (ν/10) α ξ ∧
      ∃ b c w r e s, Reserve n d (n / scale d + 1) x ν α lam ξ b c w r e s:= by
    filter_upwards [pack,eventually_ge_atTop 1600,eventually_ge_atTop (scale d ^ 2),
      eventuallyLarge 3 lam hl,eventuallyLarge 2000000 ν hv,
      eventuallyLarge (36*24^3*64/lam^6) 1 one_pos,eventuallyLarge 1 B hb,
      eventuallyLarge 1 C hc,tailRoom B C ν hb.le hc gap'] with n pk hn huge large big split bs cs tail
    exact ⟨pk,reserve hd hn huge hx tx (congrArg (· + 1) (floorScale hm)) hv eq hc ec hb
      bv.le pa av.le ab.le hl la.le lx.le large.le big.le (by simpa using split) bs.le cs.le tail⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨lam/2,by positivity,N,?_⟩
  intro n hn _ R I T sub many tot p lo hi deg co trees a _ _ _ defa
  obtain ⟨pk,b,c,w,r,e,s,q⟩ := hN n hn
  subst a
  refine assemble R T sub many tot (p:= p) rfl lo hi ?_ ?_ trees hd rfl q pk
  · intro i
    linarith only [deg i]
  · intro i j ne
    have ce : Cap05.cell R i j = univ.filter (fun z => R.Adj i z ∧ R.Adj j z):= by
      ext z; simp [Cap05.cell]
    rw [ce]
    linarith only [co i j ne]
end Cap16
end
theorem OMA.tail : LeafReduction.H1 :=
  Cap05.reduce Cap16.tested
end
section
open Finset
open scoped Classical
namespace LeafS
variable {K Z : Type} [DecidableEq K] [DecidableEq Z]
lemma perfect [Nonempty Z] (A : Finset K) (B : Finset Z) (D : K → Z → Prop)
    (eq : A.card = B.card)
    (row : ∀ k ∈ A, 2 * (B.filter (D k)).card ≤ A.card)
    (col : ∀ z ∈ B, 2 * (A.filter fun k => D k z).card ≤ A.card) :
    ∃ f : K → Z, Set.InjOn f A ∧ A.image f = B ∧ ∀ k ∈ A, ¬ D k (f k):= by
  let N (k : A):= B.filter fun z => ¬ D k.val z
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion N).card:= by
    intro S
    by_cases h : 2 * S.card ≤ A.card
    · by_cases he : S.Nonempty
      · obtain ⟨k, hk⟩ := he
        have sub : N k ⊆ S.biUnion N:= fun z hz => mem_biUnion.mpr ⟨k, hk, hz⟩
        refine le_trans ?_ (card_le_card sub)
        have e:= card_filter_add_card_filter_not (s:= B) (D k.val)
        have r:= row k.val k.property
        unfold N
        omega
      · simp [not_nonempty_iff_eq_empty.mp he]
    · have all : B ⊆ S.biUnion N:= by
        intro z hz
        by_contra bad
        have inj : Function.Injective (fun k : A => k.val):= Subtype.val_injective
        have bound : S.card ≤ (A.filter fun k => D k z).card:= by
          refine card_le_card_of_injOn Subtype.val ?_ inj.injOn
          intro k hk
          refine mem_filter.mpr ⟨k.property, ?_⟩
          by_contra good
          exact bad (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hz, good⟩⟩)
        have c:= col z hz
        omega
      have s : S.card ≤ A.card:= by simpa using card_le_univ S
      exact s.trans (eq.le.trans (card_le_card all))
  obtain ⟨g, gi, gm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  let f (k : K):= if h : k ∈ A then g ⟨k,h⟩ else Classical.arbitrary Z
  have fi : Set.InjOn f A:= by
    intro x hx y hy e
    have h : g ⟨x,hx⟩ = g ⟨y,hy⟩ := by simpa [f, show x ∈ A from hx, show y ∈ A from hy] using e
    exact congrArg Subtype.val (gi h)
  have good (k : K) (hk : k ∈ A) : f k ∈ B ∧ ¬ D k (f k):= by
    simpa [f, hk] using mem_filter.mp (gm ⟨k,hk⟩)
  refine ⟨f, fi, eq_of_subset_of_card_le ?_ ?_, fun k hk => (good k hk).2⟩
  · exact image_subset_iff.mpr fun k hk => (good k hk).1
  · rw [card_image_of_injOn fi, eq]
lemma plusOne {X : Type} [DecidableEq X] (S : Finset X) (D E P : X → Prop)
    (decomp : ∀ x, P x → D x ∨ E x)
    (one : ∀ x ∈ S, ∀ y ∈ S, E x → E y → x = y) :
    (S.filter P).card ≤ (S.filter D).card + 1:= by
  have sub : (S.filter P) ⊆ S.filter D ∪ S.filter E:= by
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    rcases decomp x h' with d | e
    · exact mem_union_left _ (mem_filter.mpr ⟨h,d⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_le_one.mpr fun x hx y hy => one x (mem_filter.mp hx).1 y
    (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
def exclude (D : K → Z → Prop) (f : K → Z) (k : K) (z : Z) : Prop:= D k z ∨ f k = z
lemma alternatives [Nonempty Z] (A : Finset K) (B : Finset Z) (eq : A.card = B.card)
    (q : ℕ) (D : K → Z → Prop)
    (row : ∀ k ∈ A, 2 * ((B.filter (D k)).card + q) ≤ A.card)
    (col : ∀ z ∈ B, 2 * ((A.filter fun k => D k z).card + q) ≤ A.card) :
    ∃ F : Fin q → K → Z,
      (∀ a, Set.InjOn (F a) A ∧ A.image (F a) = B ∧ ∀ k ∈ A, ¬ D k (F a k)) ∧
      ∀ k ∈ A, Function.Injective (fun a => F a k):= by
  induction q generalizing D with
  | zero =>
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ _ a => Fin.elim0 a⟩
  | succ q ih =>
    obtain ⟨f, fi, fm, fd⟩ := perfect A B D eq (fun k hk => by have:= row k hk; omega)
      (fun z hz => by have:= col z hz; omega)
    let E:= exclude D f
    have r (k) (hk : k ∈ A) : 2 * ((B.filter (E k)).card + q) ≤ A.card:= by
      have h:= plusOne B (D k) (fun z => f k = z) (E k) (fun _ h => h) (fun _ _ _ _ x y => x.symm.trans y)
      have:= row k hk
      omega
    have c (z) (hz : z ∈ B) : 2 * ((A.filter fun k => E k z).card + q) ≤ A.card:= by
      have h:= plusOne A (fun k => D k z) (fun k => f k = z) (fun k => E k z) (fun _ h => h)
        (fun _ hx _ hy x y => fi hx hy (x.trans y.symm))
      have:= col z hz
      omega
    obtain ⟨F, hf, sep⟩ := ih E r c
    refine ⟨Fin.cons f F, ?_, ?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => simpa using And.intro fi (And.intro fm fd)
      | succ a =>
        simp only [Fin.cons_succ]
        exact ⟨(hf a).1, (hf a).2.1, fun k hk d => (hf a).2.2 k hk (Or.inl d)⟩
    · intro k hk a b
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · exact fun _ => trivial
      · exact fun e => False.elim ((hf _).2.2 k hk (Or.inr e))
      · exact fun e => False.elim ((hf _).2.2 k hk (Or.inr e.symm))
      · exact fun e => congrArg Fin.succ (sep k hk e)
lemma sequential {X T : Type} [Nonempty X] [Fintype T] (n q L : ℕ) (hq : 0 < q)
    (p : ℕ → T → ℕ) (E : ℕ → X → T → Prop) (ok : ℕ → (ℕ → X) → Prop)
    (start : ∀ f, ok 0 f)
    (initial : (∑ t, ∏ j ∈ range n, (q + p j t)) < 2^L * q^n)
    (step : ∀ i < n, ∀ f, ok i f →
      (∀ t, ((range i).filter fun j => E j (f j) t).card < L) →
      ∃ x : Fin q → X, (∀ a, ok (i+1) (Function.update f i (x a))) ∧
        ∀ t, (univ.filter fun a => E i (x a) t).card ≤ p i t) :
    ∃ f, ok n f:= by
  let count (i : ℕ) (f : ℕ → X) (t : T):= ((range i).filter fun j => E j (f j) t).card
  let factor (i : ℕ) (t : T) (j : ℕ):= if j < i then q else q + p j t
  let W (i : ℕ) (f : ℕ → X) (t : T):= 2 ^ count i f t * ∏ j ∈ range n, factor i t j
  have inv : ∀ i ≤ n, ∃ f, ok i f ∧ (∑ t, W i f t) < 2^L * q^n:= by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => Classical.arbitrary X, start _, by simpa [W, count, factor] using initial⟩
    | succ i ih =>
      intro hi
      have lt : i < n:= hi
      obtain ⟨f, hf, small⟩ := ih lt.le
      have safe (t : T) : count i f t < L:= by
        by_contra! bad
        apply not_le.mpr small
        calc
          _ ≤ W i f t:= by
            apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
            have h : (∏ _j ∈ range n, q) ≤ ∏ j ∈ range n, factor i t j:= by
              apply prod_le_prod (by intros; omega)
              intro j _
              unfold factor
              split <;> omega
            simpa using h
          _ ≤ _:= single_le_sum (f:= W i f) (fun _ _ => Nat.zero_le _) (mem_univ t)
      obtain ⟨x, hx, hp⟩ := step i lt f hf safe
      let F (a : Fin q):= Function.update f i (x a)
      have bound (t : T) : (∑ a, W (i+1) (F a) t) ≤ q * W i f t:= by
        let R:= ∏ j ∈ (range n).erase i, factor i t j
        let w:= 2 ^ count i f t * R
        have same : (∏ j ∈ (range n).erase i, factor (i+1) t j) = R:= by
          apply prod_congr rfl
          intro j hj
          have ne:= (mem_erase.mp hj).1
          unfold factor
          split <;> split <;> first | rfl | omega
        have old : W i f t = (q + p i t) * w:= by
          unfold W
          rw [← mul_prod_erase _ _ (mem_range.mpr lt), show factor i t i = q + p i t by simp [factor]]
          unfold w R
          ring
        have new (a : Fin q) :
            W (i+1) (F a) t = q * ((if E i (x a) t then w else 0) + w):= by
          have prev : count i (F a) t = count i f t:= by
            unfold count
            congr 1
            exact filter_congr fun j hj => by
              simp only [F, Function.update_of_ne (mem_range.mp hj).ne]
          have inc : count (i+1) (F a) t =
              if E i (x a) t then count i f t + 1 else count i f t:= by
            rw [← prev]
            unfold count
            rw [range_add_one, filter_insert, show F a i = x a from Function.update_self _ _ _]
            split <;> simp
          unfold W
          rw [← mul_prod_erase _ _ (mem_range.mpr lt), same, inc,
            show factor (i+1) t i = q by simp [factor]]
          unfold w
          split <;> ring
        rw [old, sum_congr rfl (fun a _ => new a), ← mul_sum, sum_add_distrib, ← sum_filter]
        simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
        rw [add_comm q (p i t), add_mul]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp t)) _)
      have total : (∑ a, ∑ t, W (i+1) (F a) t) < q * (2^L * q^n):= by
        rw [sum_comm]
        refine lt_of_le_of_lt (sum_le_sum fun t _ => bound t) ?_
        rw [← mul_sum]
        exact Nat.mul_lt_mul_of_pos_left small hq
      have pick : ∃ a, (∑ t, W (i+1) (F a) t) < 2^L * q^n:= by
        by_contra! hall
        exact (not_le.mpr total) (by simpa using sum_le_sum (s:= univ) (fun a _ => hall a))
      obtain ⟨a, ha⟩ := pick
      exact ⟨F a, hx a, ha⟩
  obtain ⟨f,hf,_⟩ := inv n le_rfl
  exact ⟨f,hf⟩
end LeafS
namespace LeafS
lemma charge {X Y : Type} (S : Finset X) (T : Finset Y) (R : X → Y → Prop)
    (pay : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (unique : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ T, R x y → R z y → x = z) :
    S.card ≤ T.card:= by
  have aux (x : S) : ∃ y ∈ T, R x.val y:= pay x.val x.property
  choose g hg hr using aux
  have inj : Function.Injective g:= by
    intro x z e
    exact Subtype.ext (unique _ x.property _ z.property _ (hg x) (hr x) (e.symm ▸ hr z))
  rw [← card_attach (s:= S)]
  exact card_le_card_of_injOn g (fun x _ => hg x) inj.injOn
variable {n : ℕ} {K : Type} [DecidableEq K]
  (M : ℕ → Finset K) (O : ℕ → Finset (Fin n)) (C : K → Finset (Fin n))
def valid (i : ℕ) (f : ℕ → K → Fin n) : Prop :=
  ∀ j < i, Set.InjOn (f j) (M j) ∧ (M j).image (f j) = O j ∧
    ∀ k ∈ M j, f j k ∉ C k ∧ ∀ h < j, k ∈ M h → f h k ≠ f j k
def ban (i : ℕ) (f : ℕ → K → Fin n) (k : K) (z : Fin n) : Prop :=
  z ∈ C k ∨ ∃ j < i, k ∈ M j ∧ f j k = z
def event (j : ℕ) (g : K → Fin n) (t : Fin n × (K ⊕ Fin n)) : Prop :=
  Sum.elim (fun k => j < t.1.val ∧ k ∈ M j ∧ g k ∈ O t.1.val)
    (fun z => j < t.1.val ∧ z ∈ O j ∧ ∃ k ∈ M j ∩ M t.1.val, g k = z) t.2
def price (j : ℕ) (t : Fin n × (K ⊕ Fin n)) : ℕ :=
  Sum.elim (fun k => if j < t.1.val ∧ k ∈ M j then (O j ∩ O t.1.val).card else 0)
    (fun z => if j < t.1.val ∧ z ∈ O j then (M j ∩ M t.1.val).card else 0) t.2
lemma before {i L : ℕ} (hi : i < n) (f : ℕ → K → Fin n) (hf : valid M O C i f)
    (safe : ∀ t, ((range i).filter fun j => event M O j (f j) t).card < L) :
    (∀ k ∈ M i, ((O i).filter (ban M C i f k)).card ≤ (O i ∩ C k).card + L) ∧
    (∀ z ∈ O i, ((M i).filter fun k => ban M C i f k z).card ≤
      ((M i).filter fun k => z ∈ C k).card + L):= by
  let T (x : K ⊕ Fin n):= (range i).filter fun j => event M O j (f j) (⟨i,hi⟩,x)
  constructor
  · intro k _
    let S:= (O i).filter (ban M C i f k)
    have sub : O i ∩ C k ⊆ S:= fun z hz =>
      mem_filter.mpr ⟨(mem_inter.mp hz).1, Or.inl (mem_inter.mp hz).2⟩
    have d : (S \ (O i ∩ C k)).card ≤ (T (.inl k)).card:= by
      apply charge _ _ (fun z j => f j k = z)
      · intro z hz
        obtain ⟨h, no⟩ := mem_sdiff.mp hz
        obtain ⟨ho,hb⟩ := mem_filter.mp h
        rcases hb with bad | ⟨j,hj,hk,e⟩
        · exact False.elim (no (mem_inter.mpr ⟨ho,bad⟩))
        exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj,hk,e.symm ▸ ho⟩,e⟩
      · exact fun _ _ _ _ _ _ x y => x.symm.trans y
    have h : (T (.inl k)).card < L:= safe _
    have e:= card_sdiff_add_card_eq_card sub
    change S.card ≤ _
    omega
  · intro z _
    let S:= (M i).filter fun k => ban M C i f k z
    let P:= (M i).filter fun k => z ∈ C k
    have sub : P ⊆ S:= fun k hk =>
      mem_filter.mpr ⟨(mem_filter.mp hk).1, Or.inl (mem_filter.mp hk).2⟩
    have d : (S \ P).card ≤ (T (.inr z)).card:= by
      apply charge _ _ (fun k j => k ∈ M j ∧ f j k = z)
      · intro k hk
        obtain ⟨h,no⟩ := mem_sdiff.mp hk
        obtain ⟨hm,hb⟩ := mem_filter.mp h
        rcases hb with bad | ⟨j,hj,hk',e⟩
        · exact False.elim (no (mem_filter.mpr ⟨hm,bad⟩))
        have hz : z ∈ O j:= (hf j hj).2.1 ▸ mem_image.mpr ⟨k,hk',e⟩
        exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj,hz,k,mem_inter.mpr ⟨hk',hm⟩,e⟩,hk',e⟩
      · intro x _ y _ j hj h1 h2
        exact (hf j (mem_range.mp (mem_filter.mp hj).1)).1 h1.1 h2.1 (h1.2.trans h2.2.symm)
    have h : (T (.inr z)).card < L:= safe _
    have e:= card_sdiff_add_card_eq_card sub
    change S.card ≤ P.card + L
    omega
lemma after {i q : ℕ} (F : Fin q → K → Fin n)
    (fm : ∀ a, (M i).image (F a) = O i)
    (sep : ∀ k ∈ M i, Function.Injective (fun a => F a k))
    (t : Fin n × (K ⊕ Fin n)) :
    (univ.filter fun a => event M O i (F a) t).card ≤ price M O i t:= by
  rcases t with ⟨j,k | z⟩
  · by_cases h : i < j.val ∧ k ∈ M i
    · change _ ≤ if i < j.val ∧ k ∈ M i then (O i ∩ O j.val).card else 0
      rw [if_pos h]
      apply card_le_card_of_injOn (fun a => F a k) _ (sep k h.2).injOn
      intro a ha
      have hit : i < j.val ∧ k ∈ M i ∧ F a k ∈ O j.val:= (mem_filter.mp ha).2
      exact mem_inter.mpr ⟨(fm a) ▸ mem_image_of_mem (F a) h.2, hit.2.2⟩
    · have empty : (univ.filter fun a => event M O i (F a) (j, .inl k)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hit : i < j.val ∧ k ∈ M i ∧ F a k ∈ O j.val:= (mem_filter.mp ha).2
        exact h ⟨hit.1,hit.2.1⟩
      rw [empty,card_empty]
      exact Nat.zero_le _
  · by_cases h : i < j.val ∧ z ∈ O i
    · change _ ≤ if i < j.val ∧ z ∈ O i then (M i ∩ M j.val).card else 0
      rw [if_pos h]
      apply charge _ _ (fun a k => F a k = z)
      · intro a ha
        have hit : i < j.val ∧ z ∈ O i ∧ ∃ k ∈ M i ∩ M j.val, F a k = z:= (mem_filter.mp ha).2
        exact hit.2.2
      · exact fun a _ b _ k hk x y => sep k (mem_inter.mp hk).1 (x.trans y.symm)
    · have empty : (univ.filter fun a => event M O i (F a) (j, .inr z)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hit : i < j.val ∧ z ∈ O i ∧ ∃ k ∈ M i ∩ M j.val, F a k = z:= (mem_filter.mp ha).2
        exact h ⟨hit.1,hit.2.1⟩
      rw [empty,card_empty]
      exact Nat.zero_le _
omit [DecidableEq K] in
lemma extend {i : ℕ} {f : ℕ → K → Fin n} (hf : valid M O C i f)
    (g : K → Fin n) (hg : Set.InjOn g (M i) ∧ (M i).image g = O i ∧
      ∀ k ∈ M i, ¬ ban M C i f k (g k)) :
    valid M O C (i+1) (Function.update f i g):= by
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | h
  · rw [Function.update_self]
    refine ⟨hg.1,hg.2.1,fun k hk => ⟨fun hc => hg.2.2 k hk (Or.inl hc),?_⟩⟩
    intro l hl hm
    rw [Function.update_of_ne hl.ne]
    exact fun e => hg.2.2 k hk (Or.inr ⟨l,hl,hm,e⟩)
  · rw [Function.update_of_ne h.ne]
    obtain ⟨a,b,c⟩ := hf j h
    refine ⟨a,b,fun k hk => ⟨(c k hk).1,?_⟩⟩
    intro l hl hm
    rw [Function.update_of_ne (hl.trans h).ne]
    exact (c k hk).2 l hl hm
end LeafS
open LeafS
theorem OMA.assignLeaves : LeafReduction.H2:= by
  intro n hn K inst dec M O C q L h
  let _ : Nonempty (Fin n):= ⟨⟨0,hn⟩⟩
  obtain ⟨hq, eq, row, col, init⟩ := h
  have finish : ∃ f, valid M O C n f:= by
    refine sequential n q L hq (price M O) (event M O) (valid M O C)
      (fun _ j hj => False.elim (Nat.not_lt_zero j hj)) init ?_
    intro i hi f hf safe
    obtain ⟨r,c⟩ := before M O C hi f hf safe
    obtain ⟨F,good,sep⟩ := alternatives (M i) (O i) (eq i hi) q (ban M C i f)
      (fun k hk => by have h1:= row i hi k hk; have h2:= r k hk; omega)
      (fun z hz => by have h1:= col i hi z hz; have h2:= c z hz; omega)
    exact ⟨F, fun a => extend M O C hf (F a) (good a),
      after M O (i:= i) F (fun a => (good a).2.1) sep⟩
  obtain ⟨f,hf⟩ := finish
  exact ⟨f,fun i hi => ⟨(hf i hi).1,(hf i hi).2.1,fun k hk => ((hf i hi).2.2 k hk).1⟩,
    fun k i j hij hj hi' hj' => ((hf j hj).2.2 k hj').2 i hij hi'⟩
end
theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H2 :=
  LeafReduction.main OMA.tail OMA.assignLeaves
