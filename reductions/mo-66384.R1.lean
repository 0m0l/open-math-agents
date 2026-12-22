import OMAStatements.S_mo_66384

/-!
# Minimum-edge diameter-two graphs

Credit: @Oceanswave

Binary edge encodings exhaust all finite graphs. A primitive-recursive
test recognizes feasible codes and compares their degree sums, giving a
computable minimum finder for every order and degree bound. Explicit
graphs realize all thirteen tabulated counts. Radius-two neighborhood
covers, handshaking, and a degree second-moment bound certify optimality
at ten orders.
-/
namespace OMA.R_mo_66384_R1
open OMA.S_mo_66384
open Finset
lemma degree_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (G.neighborSet u).ncard = G.degree u := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

lemma edge_double {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ u, G.degree u = 2 * G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  exact G.sum_degrees_eq_twice_card_edges

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
lemma witness_checks (i : Fin 13) :
  let witnesses : List ℕ := [6,
    2184,
    898,
    232458,
    2207646754356,
    4027589830,
    4534394578716968,
    604463846767212318040588,
    649037262087697175391907959964944,
    2722258935377416670254224229219022752128,
    45677501352911121840887639025145968785348757656,
    93536105224744533498126534191363106075380298091532,
    12554395038562065526973374415905940146349477373008197339216]
  let n := i.val+3
  let c := witnesses[i.val]!
  let adj := fun u v : Fin n => u ≠ v ∧ ((u<v ∧ c.testBit (u.val*n+v.val) = true) ∨
    (v<u ∧ c.testBit (v.val*n+u.val) = true))
  let deg := fun u : Fin n => (univ.filter (adj u)).card
  (∀ u, deg u ≤ 4) ∧ (∀ u v, u=v ∨ adj u v ∨ ∃ w, adj u w ∧ adj w v) ∧
  (∃ u v, u ≠ v ∧ ¬ adj u v) ∧ (∑ u, deg u) = 2*degreeFourTable[i.val]! := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
lemma table_upper (i : Fin 13) : ∃ c, qualifies 4 (graphOfCode (i.val+3) c) ∧
    (graphOfCode (i.val+3) c).edgeSet.ncard = degreeFourTable[i.val]! := by
  let adjDec (n c : ℕ) : DecidableRel (graphOfCode n c).Adj := by
    unfold graphOfCode
    infer_instance

  let codeDeg (n c : ℕ) (u : Fin n) : ℕ :=
    (univ.filter fun w => (graphOfCode n c).Adj u w).card

  have deg_eq {n c : ℕ} (u : Fin n) : (graphOfCode n c).degree u = codeDeg n c u := by
    unfold codeDeg SimpleGraph.degree
    congr 1
    ext w
    simp

  let cert (n c e : ℕ) : Prop :=
    (∀ u, codeDeg n c u ≤ 4) ∧
    (∀ u v, u = v ∨ (graphOfCode n c).Adj u v ∨ ∃ w,
      (graphOfCode n c).Adj u w ∧ (graphOfCode n c).Adj w v) ∧
    (∃ u v, u ≠ v ∧ ¬(graphOfCode n c).Adj u v) ∧
    (∑ u, codeDeg n c u) = 2*e

  let certDec (n c e : ℕ) : Decidable (cert n c e) := by unfold cert; infer_instance

  have certify {n c e : ℕ} (h : cert n c e) :
      qualifies 4 (graphOfCode n c) ∧ (graphOfCode n c).edgeSet.ncard = e := by
    obtain ⟨hd,hr,hp,hs⟩ := h
    refine ⟨⟨fun u => ?_, hr, hp⟩, ?_⟩
    · simpa only [degree_ncard,deg_eq] using hd u
    · have hh := edge_double (graphOfCode n c)
      simp only [deg_eq] at hh
      omega

  let witnesses : List ℕ := [6,
    2184,
    898,
    232458,
    2207646754356,
    4027589830,
    4534394578716968,
    604463846767212318040588,
    649037262087697175391907959964944,
    2722258935377416670254224229219022752128,
    45677501352911121840887639025145968785348757656,
    93536105224744533498126534191363106075380298091532,
    12554395038562065526973374415905940146349477373008197339216]
  refine ⟨witnesses[i.val]!, certify ?_⟩
  exact witness_checks i

lemma represent {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ c < 2^(n*n), graphOfCode n c = G := by
  classical
  let S := (range (n*n)).filter fun k => ∃ u v : Fin n,
    G.Adj u v ∧ k = u.val*n+v.val
  let c := Finset.equivBitIndices.symm S
  have readBit (u v : Fin n) :
      (c % 2^(n*n)).testBit (u.val*n+v.val) = true ↔ G.Adj u v := by
    have hi : u.val*n+v.val < n*n := calc
      _ < u.val*n+n := Nat.add_lt_add_left v.isLt _
      _ = (u.val+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ u.isLt
    have hm (k : ℕ) : c.testBit k = true ↔ k ∈ S := by
      have he : Finset.equivBitIndices c = S := Finset.equivBitIndices.apply_symm_apply _
      rw [← he,Finset.equivBitIndices_apply,List.mem_toFinset,Nat.mem_bitIndices]
    rw [Nat.testBit_mod_two_pow]
    simp only [hi,decide_true,Bool.true_and,hm,S,mem_filter,mem_range,true_and]
    constructor
    · rintro ⟨a,b,hab,he⟩
      have hn : 0 < n := by omega
      have hdiv := congrArg (· / n) he
      have hmod := congrArg (· % n) he
      simp [Nat.mul_comm _ n, Nat.add_comm (n * _) _, Nat.add_mul_div_left,
        Nat.div_eq_of_lt v.isLt, Nat.div_eq_of_lt b.isLt,hn] at hdiv
      simp [Nat.mul_comm _ n, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      have h₁ : u = a := Fin.ext hdiv
      have h₂ : v = b := Fin.ext hmod
      simpa [h₁,h₂] using hab
    · intro h
      exact ⟨u,v,h,rfl⟩
  refine ⟨c % 2^(n*n),Nat.mod_lt _ (by positivity), ?_⟩
  apply SimpleGraph.ext
  funext u v
  apply propext
  simp only [graphOfCode,SimpleGraph.fromRel_adj,readBit]
  constructor
  · rintro ⟨_, ⟨_,h⟩ | ⟨_,h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨h.ne,?_⟩
    rcases lt_or_gt_of_ne h.ne with h' | h'
    · exact Or.inl ⟨h',h⟩
    · exact Or.inr ⟨h',h.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
lemma general_finder : ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧
    ∀ n D, (F n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
    ∀ c, F n D = c+1 → qualifies D (graphOfCode n c) ∧
      ∀ G : SimpleGraph (Fin n), qualifies D G →
        (graphOfCode n c).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let adjDec (n c : ℕ) : DecidableRel (graphOfCode n c).Adj := by
    unfold graphOfCode
    infer_instance

  let codeDeg (n c : ℕ) (u : Fin n) : ℕ :=
    (univ.filter fun w => (graphOfCode n c).Adj u w).card

  have deg_eq {n c : ℕ} (u : Fin n) : (graphOfCode n c).degree u = codeDeg n c u := by
    unfold codeDeg SimpleGraph.degree
    congr 1
    ext w
    simp

  let arc (n c u v : ℕ) : Prop :=
    (u<v ∧ c.testBit (u*n+v) = true) ∨ (v<u ∧ c.testBit (v*n+u) = true)

  let arcDec (n c u v : ℕ) : Decidable (arc n c u v) := by unfold arc; infer_instance

  let valence (n c u : ℕ) : ℕ := ∑ v ∈ range n, if arc n c u v then 1 else 0

  let weight (n c : ℕ) : ℕ := ∑ u ∈ range n, valence n c u

  let good (n D c : ℕ) : Prop :=
    (∀ u < n, valence n c u ≤ D) ∧
    (∀ u < n, ∀ v < n, u=v ∨ arc n c u v ∨ ∃ w < n, arc n c u w ∧ arc n c w v) ∧
    (∃ u < n, ∃ v < n, u≠v ∧ ¬arc n c u v)

  have arc_iff {n c : ℕ} (u v : Fin n) :
      arc n c u.val v.val ↔ (graphOfCode n c).Adj u v := by
    simp only [arc,graphOfCode,SimpleGraph.fromRel_adj]
    constructor
    · intro h
      exact ⟨h.elim (fun q => ne_of_lt q.1) (fun q => ne_of_gt q.1), h⟩
    · exact And.right

  have valence_eq {n c : ℕ} (u : Fin n) : valence n c u.val = (graphOfCode n c).degree u := by
    unfold valence
    rw [← Fin.sum_univ_eq_sum_range,deg_eq]
    unfold codeDeg
    rw [Finset.card_filter]
    simp only [arc_iff]

  have weight_eq (n c : ℕ) : weight n c = 2*(graphOfCode n c).edgeSet.ncard := by
    unfold weight
    rw [← Fin.sum_univ_eq_sum_range, ← edge_double]
    simp only [valence_eq]

  have good_iff (n D c : ℕ) : good n D c ↔ qualifies D (graphOfCode n c) := by
    unfold good qualifies
    simp only [degree_ncard, ← valence_eq, ← arc_iff, ← Fin.val_inj, Fin.forall_iff, Fin.exists_iff, ne_eq, exists_prop]


  have prPow : Primrec (fun k : ℕ => 2^k) := by
    refine (Primrec.nat_rec₁ (f := fun _ r => r*2) 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq ?_
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa only [Nat.rec_add_one,pow_succ] using congrArg (·*2) ih

  have prSum {α : Type} [Primcodable α] {n : α → ℕ} {f : α × ℕ → ℕ} (hn : Primrec n) (hf : Primrec f) :
      Primrec (fun a => ∑ i ∈ range (n a), f (a,i)) := by
    refine (Primrec.nat_rec' (h := fun a t => t.2 + f (a,t.1)) hn (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂).of_eq ?_
    intro a
    generalize n a = k
    induction k with
    | zero => simp
    | succ k ih => simp [sum_range_succ,ih]

  have prAll {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → Prop} (hn : Primrec n) (hp : PrimrecPred p) :
      PrimrecPred (fun a => ∀ i < n a, p (a,i)) := by
    have hh : PrimrecRel (fun (a : α) (i : ℕ) => p (a,i)) := hp
    exact (hh.swap.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

  have prEx {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → Prop} (hn : Primrec n) (hp : PrimrecPred p) :
      PrimrecPred (fun a => ∃ i < n a, p (a,i)) := by
    have hh : PrimrecRel (fun (a : α) (i : ℕ) => p (a,i)) := hp
    exact (hh.swap.exists_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

  have prArc {α : Type} [Primcodable α] {n c u v : α → ℕ} (hn : Primrec n) (hc : Primrec c) (hu : Primrec u)
      (hv : Primrec v) : PrimrecPred (fun a => arc (n a) (c a) (u a) (v a)) := by
    have ordered {x y : α → ℕ} (hx : Primrec x) (hy : Primrec y) :
        PrimrecPred (fun a => x a < y a ∧ (c a).testBit (x a*n a+y a) = true) := by
      simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      exact (Primrec.nat_lt.comp hx hy).and (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_div.comp hc (prPow.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hx hn) hy))) (Primrec.const 2)) (Primrec.const 1))
    exact (ordered hu hv).or (ordered hv hu)

  have prValence {α : Type} [Primcodable α] {n c u : α → ℕ} (hn : Primrec n) (hc : Primrec c) (hu : Primrec u) :
      Primrec (fun a => valence (n a) (c a) (u a)) := by
    exact prSum hn <| Primrec.ite (prArc (hn.comp Primrec.fst) (hc.comp Primrec.fst)
      (hu.comp Primrec.fst) Primrec.snd) (Primrec.const 1) (Primrec.const 0)

  have prWeight {α : Type} [Primcodable α] {n c : α → ℕ} (hn : Primrec n) (hc : Primrec c) :
      Primrec (fun a => weight (n a) (c a)) :=
    prSum hn (prValence (hn.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd)

  have prClose {α : Type} [Primcodable α] {N C U V : α → ℕ}
        (hN : Primrec N) (hC : Primrec C) (hU : Primrec U) (hV : Primrec V) :
        PrimrecPred (fun a => U a = V a ∨ arc (N a) (C a) (U a) (V a) ∨
          ∃ w < N a, arc (N a) (C a) (U a) w ∧ arc (N a) (C a) w (V a)) :=
      (Primrec.eq.comp hU hV).or <| (prArc hN hC hU hV).or <| prEx hN <|
        (prArc (hN.comp Primrec.fst) (hC.comp Primrec.fst) (hU.comp Primrec.fst) Primrec.snd).and
        (prArc (hN.comp Primrec.fst) (hC.comp Primrec.fst) Primrec.snd (hV.comp Primrec.fst))

  have prGood {α : Type} [Primcodable α] {n D c : α → ℕ} (hn : Primrec n) (hD : Primrec D) (hc : Primrec c) :
      PrimrecPred (fun a => good (n a) (D a) (c a)) := by
    have hdeg := prAll hn (Primrec.nat_le.comp
      (prValence (hn.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd) (hD.comp Primrec.fst))
    have hn' := (hn.comp (Primrec.fst (α := α) (β := ℕ))).comp (Primrec.fst (β := ℕ))
    have hc' := (hc.comp (Primrec.fst (α := α) (β := ℕ))).comp (Primrec.fst (β := ℕ))
    have hu : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
    have hv : Primrec (fun a : (α × ℕ) × ℕ => a.2) := Primrec.snd
    have close := prClose hn' hc' hu hv
    have closeRows := prAll (hn.comp (Primrec.fst (β := ℕ))) close
    have allClose := prAll hn closeRows
    have missing := ((Primrec.eq.comp hu hv).not).and (prArc hn' hc' hu hv).not
    have missRows := prEx (hn.comp (Primrec.fst (β := ℕ))) missing
    exact hdeg.and (allClose.and (prEx hn missRows))



  let answer (n D k : ℕ) : Prop :=
    (k=0 ∧ ∀ c < 2^(n*n), ¬good n D c) ∨
    (0<k ∧ good n D (k-1) ∧ ∀ c < 2^(n*n), ¬good n D c ∨ weight n (k-1) ≤ weight n c)

  have prAnswer : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => answer p.1.1 p.1.2 p.2) := by
    let hn : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let hD : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    let hk : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
    have hb := prPow.comp (Primrec.nat_mul.comp hn hn)
    have hc := Primrec.nat_sub.comp hk (Primrec.const 1)
    have hgc := prGood (hn.comp (Primrec.fst (β := ℕ))) (hD.comp Primrec.fst) Primrec.snd
    exact ((Primrec.eq.comp hk (Primrec.const 0)).and (prAll hb hgc.not)).or
      ((Primrec.nat_lt.comp (Primrec.const 0) hk).and ((prGood hn hD hc).and
      (prAll hb (hgc.not.or (Primrec.nat_le.comp ((prWeight hn hc).comp Primrec.fst)
        (prWeight (hn.comp Primrec.fst) Primrec.snd))))))

  have answer_exists (n D : ℕ) : ∃ k, answer n D k := by
    classical
    let S := (range (2^(n*n))).filter (good n D)
    by_cases h : S.Nonempty
    · obtain ⟨c,hc,hm⟩ := S.exists_min_image (weight n) h
      refine ⟨c+1,Or.inr ⟨by omega,by simpa using (mem_filter.mp hc).2,?_⟩⟩
      intro b hb
      by_cases hg : good n D b
      · exact Or.inr (by simpa using hm b (mem_filter.mpr ⟨mem_range.mpr hb,hg⟩))
      · exact Or.inl hg
    · exact ⟨0,Or.inl ⟨rfl, fun c hc hg => h ⟨c,mem_filter.mpr ⟨mem_range.mpr hc,hg⟩⟩⟩⟩

  let finder (n D : ℕ) : ℕ := by
    classical
    exact Nat.find (answer_exists n D)

  have finder_computable : Computable₂ finder := by
    classical
    exact Computable.find (P := fun p : ℕ × ℕ => answer p.1 p.2)
      prAnswer.computablePred (fun p => answer_exists p.1 p.2)

  have finder_spec (n D : ℕ) :
      (finder n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
      ∀ c, finder n D = c+1 → qualifies D (graphOfCode n c) ∧
        ∀ G : SimpleGraph (Fin n), qualifies D G →
          (graphOfCode n c).edgeSet.ncard ≤ G.edgeSet.ncard := by
    classical
    have ha : answer n D (finder n D) := Nat.find_spec (answer_exists n D)
    rcases ha with ⟨hz,hn⟩ | ⟨hp,hg,hm⟩
    · refine ⟨⟨fun _ ⟨G,hG⟩ => ?_, fun _ => hz⟩,fun c he => by omega⟩
      obtain ⟨c,hc,rfl⟩ := represent G
      exact hn c hc ((good_iff ..).mpr hG)
    · constructor
      · constructor
        · omega
        · intro h
          exact (h ⟨_,(good_iff ..).mp hg⟩).elim
      · intro c he
        rw [he,Nat.add_sub_cancel] at hg hm
        refine ⟨(good_iff ..).mp hg,?_⟩
        intro G hG
        obtain ⟨b,hb,rfl⟩ := represent G
        have hh := (hm b hb).resolve_left (not_not_intro ((good_iff ..).mpr hG))
        simp only [weight_eq] at hh
        omega
  exact ⟨finder,finder_computable,finder_spec⟩
lemma ball_bound {n D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (v : Fin n) :
    n ≤ (∑ w ∈ G.neighborFinset v, G.degree w) + 1 := by
  let block (w : Fin n) := insert w ((G.neighborFinset w).erase v)
  let cover := (G.neighborFinset v).biUnion block
  have hall : univ ⊆ insert v cover := by
    intro x _
    by_cases hx : x = v
    · simp [hx]
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    rcases h.2.1 v x with he | he | ⟨w,hw,hwx⟩
    · exact (hx he.symm).elim
    · exact ⟨x, (G.mem_neighborFinset _ _).mpr he, mem_insert_self _ _⟩
    · exact ⟨w, (G.mem_neighborFinset _ _).mpr hw, mem_insert_of_mem <|
        mem_erase.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr hwx⟩⟩
  have hb (w : Fin n) (hw : w ∈ G.neighborFinset v) : (block w).card ≤ G.degree w := by
    have hv : v ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp hw).symm
    have := card_insert_le w ((G.neighborFinset w).erase v)
    have := Finset.card_erase_add_one hv
    change (insert w ((G.neighborFinset w).erase v)).card ≤ (G.neighborFinset w).card
    omega
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ (insert v cover).card := card_le_card hall
    _ ≤ cover.card + 1 := card_insert_le _ _
    _ ≤ (∑ w ∈ G.neighborFinset v, (block w).card) + 1 :=
      Nat.add_le_add_right card_biUnion_le 1
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum hb) 1

lemma local_lower {n D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (v : Fin n) : n ≤ G.degree v * D + 1 := by
  apply (ball_bound h v).trans
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _w ∈ G.neighborFinset v, D := sum_le_sum fun w _ => by
      simpa only [degree_ncard] using h.1 w
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, SimpleGraph.card_neighborFinset_eq_degree]

lemma uniform_edges {n D k : ℕ} {G : SimpleGraph (Fin n)} (h : qualifies D G)
    (hk : ∀ d : ℕ, n ≤ d * D + 1 → k ≤ d) : n*k ≤ 2*G.edgeSet.ncard := by
  classical
  rw [← edge_double]
  calc
    _ = ∑ _v : Fin n, k := by simp
    _ ≤ _ := sum_le_sum fun v _ => hk _ (local_lower h v)

lemma connected_edges {n D : ℕ} {G : SimpleGraph (Fin n)} (h : qualifies D G) :
    n ≤ G.edgeSet.ncard + 1 := by
  obtain ⟨v, _, _⟩ := h.2.2
  have hc : G.Connected := by
    apply (G.connected_iff_exists_forall_reachable).mpr
    refine ⟨v, fun w => ?_⟩
    rcases h.2.1 v w with rfl | hu | ⟨x,hx,hw⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hu.reachable
    · exact hx.reachable.trans hw.reachable
  simpa [Set.ncard_eq_toFinset_card',Set.toFinset_card, Nat.card_eq_fintype_card] using
    hc.card_vert_le_card_edgeSet_add_one
lemma second_moment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w = ∑ w, G.degree w * G.degree w := by
  have hs (v) : G.neighborFinset v = univ.filter (G.Adj v) := by ext x; simp
  simp_rw [hs, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp_rw [show ∀ v, G.Adj v w ↔ G.Adj w v from fun v => G.adj_comm v w]
  rw [← sum_filter, ← hs]
  simp

lemma secant_sum {n D l : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (hl : ∀ d : ℕ, n ≤ d*D+1 → l ≤ d) :
    (∑ v, G.degree v * G.degree v) + n*(D*l) ≤ (D+l)*(2*G.edgeSet.ncard) := by
  have hquad (v : Fin n) : G.degree v * G.degree v + D*l ≤ (D+l)*G.degree v := by
    have hd : G.degree v ≤ D := by simpa only [degree_ncard] using h.1 v
    have hlow := hl _ (local_lower h v)
    nlinarith [Nat.sub_add_cancel hd, Nat.sub_add_cancel hlow,
      Nat.zero_le ((D-G.degree v)*(G.degree v-l))]
  have hbound := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hquad v)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum, edge_double] at hbound
  exact hbound

lemma degree_inequality {n D l : ℕ} {G : SimpleGraph (Fin n)} (h : qualifies D G)
    (hl : ∀ d : ℕ, n ≤ d*D+1 → l ≤ d) :
    n*(n-1) + n*(D*l) ≤ (D+l)*(2*G.edgeSet.ncard) := by
  classical
  have hfirst (v : Fin n) : n-1 ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
    have := ball_bound h v
    omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hfirst v)
  rw [second_moment] at hsum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  exact (Nat.add_le_add_right hsum _).trans (secant_sum h hl)

lemma eight_edges {G : SimpleGraph (Fin 8)} (h : qualifies 4 G) : 11 ≤ G.edgeSet.ncard := by
  classical
  by_cases high : ∃ v, G.degree v = 4
  · obtain ⟨v,hv⟩ := high
    have low (w : Fin 8) : 2 ≤ G.degree w := by have := local_lower h w; omega
    have strict : 7 < ∑ w ∈ G.neighborFinset v, G.degree w := by
      have hh := sum_le_sum (s := G.neighborFinset v) (fun w _ => low w)
      simp only [sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,hv] at hh
      omega
    have hsum := sum_lt_sum (s := (univ : Finset (Fin 8)))
      (f := fun _ => 7) (g := fun u => ∑ w ∈ G.neighborFinset u, G.degree w)
      (fun x _ => by have := ball_bound h x; omega) ⟨v,mem_univ _,strict⟩
    rw [second_moment] at hsum
    norm_num at hsum
    have hh := secant_sum (l := 2) h (by omega)
    omega
  · have h' : qualifies 3 G := by
      refine ⟨fun v => ?_,h.2⟩
      rw [degree_ncard]
      have hD := h.1 v
      rw [degree_ncard] at hD
      have hh : G.degree v ≠ 4 := fun he => high ⟨v,he⟩
      omega
    have hh := uniform_edges (k := 3) h' (by omega)
    omega
/-- The remaining lower bound on nine vertices. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 9), qualifies 4 G → 14 ≤ G.edgeSet.ncard
/-- The remaining lower bound on twelve vertices. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 12), qualifies 4 G → 21 ≤ G.edgeSet.ncard
/-- The remaining lower bound on thirteen vertices. -/
def H3 : Prop := ∀ G : SimpleGraph (Fin 13), qualifies 4 G → 24 ≤ G.edgeSet.ncard

lemma table_lower (h₁ : H1) (h₂ : H2) (h₃ : H3) (i : Fin 13) :
    ∀ G : SimpleGraph (Fin (i.val+3)), qualifies 4 G → degreeFourTable[i.val]! ≤ G.edgeSet.ncard := by
  fin_cases i <;> intro G h
  · change 2 ≤ _; have := connected_edges (n := 3) h; omega
  · change 3 ≤ _; have := connected_edges (n := 4) h; omega
  · change 4 ≤ _; have := connected_edges (n := 5) h; omega
  · change 7 ≤ _; have := degree_inequality (n := 6) (l := 2) h (by omega); omega
  · change 9 ≤ _; have := degree_inequality (n := 7) (l := 2) h (by omega); omega
  · exact eight_edges h
  · exact h₁ G h
  · change 15 ≤ _; have := uniform_edges (n := 10) (k := 3) h (by omega); omega
  · change 18 ≤ _; have := degree_inequality (n := 11) (l := 3) h (by omega); omega
  · exact h₂ G h
  · exact h₃ G h
  · change 28 ≤ _; have := uniform_edges (n := 14) (k := 4) h (by omega); omega
  · change 30 ≤ _; have := uniform_edges (n := 15) (k := 4) h (by omega); omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_66384.main := by
  intro h₁ h₂ h₃
  obtain ⟨finder,hcomp,finder_spec⟩ := general_finder
  refine ⟨finder,hcomp,finder_spec,?_⟩
  intro i
  obtain ⟨a,ha,he⟩ := table_upper i
  obtain ⟨hz,hm⟩ := finder_spec (i.val+3) 4
  have hp : finder (i.val+3) 4 ≠ 0 := fun h => hz.mp h ⟨_,ha⟩
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨hq,hmin⟩ := hm c hc
  exact ⟨c,hc,le_antisymm ((hmin _ ha).trans he.le) (table_lower h₁ h₂ h₃ i _ hq)⟩

end OMA.R_mo_66384_R1
