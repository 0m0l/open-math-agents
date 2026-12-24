import OMAReductions.R_oeis_a395970_R3
import Mathlib

-- The finite completion criterion below is due to @Air-crypto (merged R1)
-- and @vick33. The operation stripping r from a single label and padding
-- the new index with fresh p-labels is adapted from @rothsa's cap_step.
-- We retain the distinguished label supplied by lexicographic minimality.
namespace PrimeSquareExchange
open OMA.S_oeis_a395970
private def start (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := B + ∑ j ∈ Finset.range i, c j
private def kids (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := Finset.Ico (start B c i) (start B c (i+1))
private def parents (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := (Finset.range i).filter (fun j => i ∈ kids B c j)

private theorem start_zero (B : ℕ) (c : ℕ → ℕ) : start B c 0=B := by simp [start]
private theorem start_succ (B : ℕ) (c : ℕ → ℕ) (i : ℕ) : start B c (i+1)=start B c i+c i := by
  simp [start,Finset.sum_range_succ,Nat.add_assoc]
private theorem start_mono (B : ℕ) (c : ℕ → ℕ) : Monotone (start B c) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega
private theorem start_lb {B : ℕ} {c : ℕ → ℕ} (seed : B < start B c B)
    (grow : ∀ i, B ≤ i → 0<c i) (i : ℕ) : i < start B c i := by
  by_cases h : i<B
  · exact h.trans_le (by simp [start])
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  induction t with
  | zero => simpa using seed
  | succ t ih =>
    rw [Nat.add_succ,start_succ]
    have := grow (B+t) (by omega)
    omega

private theorem parent_unique {B : ℕ} {c : ℕ → ℕ} {i j k : ℕ}
    (hj : i ∈ kids B c j) (hk : i ∈ kids B c k) : j=k := by
  have aj := Finset.mem_Ico.mp hj
  have ak := Finset.mem_Ico.mp hk
  rcases lt_trichotomy j k with h | h | h
  · have := start_mono B c (show j+1 ≤ k by omega)
    omega
  · exact h
  · have := start_mono B c (show k+1 ≤ j by omega)
    omega

private theorem parent_count {B : ℕ} {c : ℕ → ℕ} (hs : ∀ i, i < start B c i) (i : ℕ) :
    (parents B c i).card = if B ≤ i then 1 else 0 := by
  split_ifs with h
  · have hex : ∃ k, i < start B c k := ⟨i,hs i⟩
    let u := Nat.find hex
    have hu : i < start B c u := Nat.find_spec hex
    have h0 : u ≠ 0 := by intro hz; rw [hz,start_zero] at hu; omega
    let j := u-1
    have hju : j+1=u := by dsimp [j]; omega
    have hj : start B c j ≤ i := le_of_not_gt (Nat.find_min hex (show j<u by omega))
    have hjk : i ∈ kids B c j := Finset.mem_Ico.mpr ⟨hj,by rwa [hju]⟩
    have hji : j < i := (hs j).trans_le hj
    have hr : parents B c i = {j} := by
      ext k
      simp only [parents,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      exact ⟨fun h => parent_unique h.2 hjk, fun he => he ▸ ⟨hji,hjk⟩⟩
    simp [hr]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).2
    have low : B ≤ start B c j := by simp [start]
    omega

private def tags (n B : ℕ) (c : ℕ → ℕ) (i : ℕ) :=
  if i < n then ∅ else insert i (kids B c i)

private theorem tags_touch {n B : ℕ} {c : ℕ → ℕ}
    (hb : n ≤ B) (zero : ∀ i, i<n → c i=0) {i j : ℕ} (hne : j ≠ i) :
    ((tags n B c i) ∩ (tags n B c j)).Nonempty ↔ j ∈ kids B c i ∨ i ∈ kids B c j := by
  have eligible {a b : ℕ} (h : a ∈ kids B c b) : n ≤ b ∧ n ≤ a := by
    have hI := Finset.mem_Ico.mp h
    rw [start_succ] at hI
    have lo : B ≤ start B c b := by simp [start]
    by_contra! hc
    by_cases hsmall : b < n
    · have := zero b hsmall
      omega
    · exact (not_lt_of_ge (hb.trans (lo.trans hI.1))) (hc (by omega))
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    unfold tags at hi hj
    split_ifs at hi with hs
    · simp at hi
    split_ifs at hj with ht
    · simp at hj
    rcases Finset.mem_insert.mp hi with rfl | hix
    · rcases Finset.mem_insert.mp hj with he | hjx
      · exact (hne he.symm).elim
      · exact Or.inr hjx
    · rcases Finset.mem_insert.mp hj with rfl | hjx
      · exact Or.inl hix
      · exact (hne (parent_unique hjx hix)).elim
  · rintro (h|h)
    · obtain ⟨hi,hj⟩ := eligible h
      exact ⟨j,by simp [tags,not_lt.mpr hi,not_lt.mpr hj,h]⟩
    · obtain ⟨hj,hi⟩ := eligible h
      exact ⟨i,by simp [tags,not_lt.mpr hi,not_lt.mpr hj,h]⟩

private def prefixNeighbors (B : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  (Finset.range B).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))

private def quota (n B : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  if i<n then 0 else i - (prefixNeighbors B b i).card - (if B ≤ i then 1 else 0)

private theorem overlap_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 < a.gcd b ↔ (a.primeFactors ∩ b.primeFactors).Nonempty := by
  constructor
  · intro h
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n := a.gcd b) (by omega)
    exact ⟨p,Finset.mem_inter.mpr ⟨hp.mem_primeFactors (hdiv.trans (Nat.gcd_dvd_left ..)) ha,
      hp.mem_primeFactors (hdiv.trans (Nat.gcd_dvd_right ..)) hb⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hpa,hpb⟩ := Finset.mem_inter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpa).one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha))
        (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)))

private noncomputable def newPrime (M j : ℕ) := Nat.nth Nat.Prime (M+j+1)

private theorem new_prime (M j : ℕ) : (newPrime M j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem new_large (M j : ℕ) : M < newPrime M j := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (M+j+1)
  exact (show M < M+j+1 by omega).trans_le h

private theorem new_inj (M : ℕ) : Function.Injective (newPrime M) := by
  intro i j h
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

private noncomputable def labels (M : ℕ) (b : ℕ → ℕ) (tag : ℕ → Finset ℕ) (i : ℕ) :=
  (b i).primeFactors ∪ (tag i).image (newPrime M)

private theorem labels_prime {M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ} {i p : ℕ}
    (hp : p ∈ labels M b tag i) : p.Prime := by
  rcases Finset.mem_union.mp hp with h|h
  · exact Nat.prime_of_mem_primeFactors h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact new_prime _ _

private theorem labels_touch {M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ} (bound : ∀ j, b j ≤ M)
    (pos : ∀ j, 0<b j) (i j : ℕ) :
    ((labels M b tag i) ∩ (labels M b tag j)).Nonempty ↔
    1 < (b i).gcd (b j) ∨ ((tag i) ∩ (tag j)).Nonempty := by
  rw [overlap_iff (pos i).ne' (pos j).ne']
  have sep {a t : ℕ} : newPrime M t ∉ (b a).primeFactors := by
    intro h
    exact (not_le_of_gt (new_large M t)) ((Nat.le_of_dvd (pos a) (Nat.dvd_of_mem_primeFactors h)).trans (bound a))
  simp only [Finset.Nonempty, Finset.mem_inter,labels,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨p,hi,hj⟩
    rcases hi with hix | ⟨a,ha,rfl⟩
    · rcases hj with hjx | ⟨u,hu,rfl⟩
      · exact Or.inl ⟨_,hix,hjx⟩
      · exact (sep hix).elim
    · rcases hj with hjx | ⟨u,hu,he⟩
      · exact (sep hjx).elim
      · exact Or.inr ⟨a,ha,(new_inj M he) ▸ hu⟩
  · rintro (⟨p,hi,hj⟩ | ⟨p,hi,hj⟩)
    · exact ⟨p,Or.inl hi,Or.inl hj⟩
    · exact ⟨newPrime M p,Or.inr ⟨p,hi,rfl⟩,Or.inr ⟨p,hj,rfl⟩⟩

private noncomputable def encoded (n M : ℕ) (b : ℕ → ℕ) (tag : ℕ → Finset ℕ) (i : ℕ) :=
  if i<n then b i else (∏ p ∈ labels M b tag i,p)^2

private theorem encoded_factors {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (ht : ∀ i, i<n → tag i=∅) (i : ℕ) :
    (encoded n M b tag i).primeFactors = labels M b tag i := by
  unfold encoded
  split_ifs with h
  · simp [labels,ht i h]
  · rw [Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),Nat.primeFactors_prod (fun _ h => labels_prime h)]

private theorem encoded_pos {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (hb : ∀ i, 0<b i) (i : ℕ) : 0<encoded n M b tag i := by
  unfold encoded
  split_ifs with h
  · exact hb i
  · exact pow_pos (Finset.prod_pos (fun p hp => (labels_prime hp).pos)) _

private theorem encoded_nonprime {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (hb : ∀ i, i<n → ¬ (b i).Prime) (i : ℕ) : ¬ (encoded n M b tag i).Prime := by
  unfold encoded
  split_ifs with h
  · exact hb i h
  · exact Nat.Prime.not_prime_pow (by decide)

/-- Complete a finite seed by attaching its unfilled degrees to disjoint blocks of children. A new prime labels each new edge. -/
private theorem extend_graph (n B M : ℕ) (b : ℕ → ℕ) (hB : 2 ≤ B) (hnb : n ≤ B)
    (pos : ∀ i, 0 < b i) (bound : ∀ i, b i ≤ M)
    (pre : ∀ i, i < n → ¬ (b i).Prime) (blank : ∀ i, B ≤ i → b i=1)
    (exactD : ∀ i, i<n → (prefixNeighbors B b i).card=i)
    (cap : ∀ i, n ≤ i → i<B → (prefixNeighbors B b i).card ≤ i)
    (slack : ∃ i<B, n ≤ i ∧ (prefixNeighbors B b i).card < i) :
    ∃ f, Valid f ∧ ∀ i, i<n → f i=b i := by
  let c := quota n B b
  let tag := tags n B c
  let f := encoded n M b tag
  have cz : ∀ i, i<n → c i=0 := by intro i hi; simp [c,quota,hi]
  have bare (i : ℕ) (hi : B ≤ i) : prefixNeighbors B b i=∅ := by simp [prefixNeighbors,blank i hi]
  have grows : ∀ i, B ≤ i → 0<c i := by
    intro i hi
    simp [c,quota,not_lt.mpr (hnb.trans hi),bare i hi,hi]
    omega
  have seed : B < start B c B := by
    obtain ⟨j,hj,hjn,hd⟩ := slack
    have hpos : 0<c j := by simp [c,quota,not_lt.mpr hjn,not_le.mpr hj,hd]
    have hl : c j ≤ ∑ v ∈ Finset.range B,c v :=
      Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    unfold start
    omega
  have hs := start_lb seed grows
  have ztag : ∀ i, i<n → tag i=∅ := by intro i hi; simp [tag,tags,hi]
  have hpos : ∀ i, 0<f i := encoded_pos pos
  refine ⟨f,⟨fun i => ⟨hpos i, encoded_nonprime pre i⟩,?_⟩,?_⟩
  · intro i
    have kidsAbove {j : ℕ} (h : j ∈ kids B c i) : i < j ∧ B ≤ j := by
      have hm := (Finset.mem_Ico.mp h).1
      exact ⟨(hs i).trans_le hm,(show B ≤ start B c i by simp [start]).trans hm⟩
    have graph : {j | j ≠ i ∧ 1 < (f j).gcd (f i)} =
        ↑(prefixNeighbors B b i ∪ parents B c i ∪ kids B c i) := by
      ext j
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_union]
      by_cases he : j=i
      · subst j
        have hnot : i ∉ kids B c i := fun h => (Nat.lt_irrefl i) (kidsAbove h).1
        simp [parents,prefixNeighbors,hnot]
      rw [and_iff_right he, Nat.gcd_comm, overlap_iff (hpos i).ne' (hpos j).ne',
          encoded_factors ztag, encoded_factors ztag, labels_touch bound pos, tags_touch hnb cz he]
      simp only [prefixNeighbors,parents,Finset.mem_filter,Finset.mem_range,and_iff_right he]
      have qpar (h : i ∈ kids B c j) : j < i := (hs j).trans_le (Finset.mem_Ico.mp h).1
      have hold (h : 1 < (b i).gcd (b j)) : j < B := by
        by_contra! hj
        simp [blank j hj] at h
      rw [Nat.gcd_comm (b j)]
      tauto
    have dop : Disjoint (prefixNeighbors B b i) (parents B c i) := by
      apply Finset.disjoint_left.mpr
      intro j hj hp
      have hz := (Finset.mem_filter.mp hp).2
      have hlarge : B ≤ i := (show B ≤ start B c j by simp [start]).trans (Finset.mem_Ico.mp hz).1
      simp [bare i hlarge] at hj
    have dpk : Disjoint (prefixNeighbors B b i ∪ parents B c i) (kids B c i) := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      rcases Finset.mem_union.mp hj with ho|hp
      · exact (Nat.not_lt_of_ge (kidsAbove hk).2) (Finset.mem_range.mp (Finset.mem_filter.mp ho).1)
      · exact (Nat.not_lt_of_ge (kidsAbove hk).1.le) (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    rw [graph,Set.encard_coe_eq_coe_finsetCard,Finset.card_union_of_disjoint dpk,Finset.card_union_of_disjoint dop,
        parent_count hs]
    have hk : (kids B c i).card=c i := by simp [kids,start_succ]
    rw [hk]
    congr 1
    by_cases hi : i<n
    · rw [exactD i hi,cz i hi,if_neg (by omega : ¬ B ≤ i)]
      omega
    by_cases hbi : B ≤ i
    · simp [c,quota,hi,hbi,bare i hbi]
      omega
    · have hb := cap i (by omega) (by omega)
      simp [c,quota,hi,hbi,hb]
  · intro i hi
    simp [f,encoded,hi]

private def adj (f : ℕ → ℕ) (i : ℕ) := {j : ℕ | j ≠ i ∧ 1  <  (f j).gcd (f i)}

private theorem finiteAdj {f : ℕ → ℕ} (h : Valid f) (i : ℕ) : (adj f i).Finite := by
  apply Set.encard_ne_top_iff.mp
  change {j : ℕ | j ≠ i ∧ 1  <  (f j).gcd (f i)}.encard ≠ ⊤
  rw [h.2]; simp

private noncomputable def ns {f : ℕ → ℕ} (h : Valid f) (i : ℕ) :=
  (finiteAdj h i).toFinset

private theorem mem_ns {f : ℕ → ℕ} (h : Valid f) (i j : ℕ) :
    j ∈ ns h i ↔ j≠i ∧ 1  <  (f j).gcd (f i) := by simp [ns,adj]

private theorem card_ns {f : ℕ → ℕ} (h : Valid f) (i : ℕ) : (ns h i).card=i := by
  have e : (adj f i).encard=i := h.2 i
  rw [(finiteAdj h i).encard_eq_coe_toFinset_card] at e
  exact_mod_cast e

private theorem square_fresh {f : ℕ → ℕ} (hf : Valid f) {n p : ℕ} (hp:p.Prime)
    (sq:f n=p^2) {i:ℕ} (hi:i < n) : ¬p ∣ f i := by
  classical
  intro hpi
  let near := fun j => insert j (ns hf j)
  have size (j:ℕ) : (near j).card = j+1 := by
    have hm : j ∉ ns hf j := by simp [mem_ns]
    simp [near,Finset.card_insert_of_notMem hm,card_ns]
  have sub : near n ⊆ near i := by
    intro j hj
    by_cases hji : j=i
    · simp [near,hji]
    have hpj : p ∣ f j := by
      rcases Finset.mem_insert.mp hj with rfl | hnj
      · rw [sq]; exact dvd_pow_self p (by decide)
      · have ho := (overlap_iff (hf.1 j).1.ne' (hf.1 n).1.ne').mp ((mem_ns hf n j).mp hnj).2
        obtain ⟨q,hq⟩ := ho
        obtain ⟨hjf,hnf⟩ := Finset.mem_inter.mp hq
        have hqp : q=p := by simpa [sq,Nat.primeFactors_pow,hp] using hnf
        exact hqp ▸ Nat.dvd_of_mem_primeFactors hjf
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (f i) (hf.1 j).1) (Nat.dvd_gcd hpj hpi)
    exact Finset.mem_insert_of_mem ((mem_ns hf i j).mpr ⟨hji,hp.one_lt.trans_le hg⟩)
  have leq := Finset.card_le_card sub
  rw [size,size] at leq
  omega

private def withEntry (a : ℕ → ℕ) (n v i : ℕ) := if i=n then v else a i


/-- A certificate consists of at most n squared future labels, each a divisor of the prefix product. Their overlaps supply the missing neighbors of each prefix index. -/
private def PrefixFeasible (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i, i < n → 0 < a i ∧ ¬ (a i).Prime) ∧
  ∃ k ≤ n*n, ∃ w : Fin k → ℕ,
    (∀ u, 0 < w u ∧ w u ∣ (Finset.range n).prod a) ∧
    ∀ i, i < n → (prefixNeighbors n a i).card +
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))).card = i

private theorem compact_with_hit {n : ℕ} {a f : ℕ → ℕ} (hf:Valid f)
    (hh:∀ i, i < n → f i=a i) {r j : ℕ} (hj : n ≤ j)
    (hr : r ∣ f j)
    (hrP : r ∣ (Finset.range n).prod a)
    (hit : ∃ i < n, j ∈ ns hf i) :
    ∃ k ≤ n*n, ∃ w : Fin k → ℕ,
      (∀ u, 0 < w u ∧ w u ∣ (Finset.range n).prod a) ∧
      (∀ i < n, (prefixNeighbors n a i).card +
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))).card = i) ∧
      ∃ u, r ∣ w u ∧ w u ∣ f j := by
  classical
  let all := (Finset.range n).biUnion (ns hf)
  let t := all.filter (n ≤ ·)
  let e := t.orderIsoOfFin rfl
  let P := (Finset.range n).prod a
  let w : Fin t.card → ℕ := fun u => (f (e u)).gcd P
  refine ⟨t.card,?_,w,?_,?_,?_⟩
  · apply (Finset.card_filter_le ..).trans
    simpa using Finset.card_biUnion_le_card_mul (Finset.range n) (ns hf) n
      (fun i hi => (card_ns hf i).le.trans (Finset.mem_range.mp hi).le)
  · intro u
    exact ⟨Nat.gcd_pos_of_pos_left _ (hf.1 _).1,Nat.gcd_dvd_right ..⟩
  · intro i hi
    have dvdP : a i ∣ P := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
    have wr (u:Fin t.card) : (w u).gcd (a i) = (f (e u)).gcd (f i) := by
      rw [hh i hi]; dsimp [w]; rw [Nat.gcd_assoc,Nat.gcd_eq_right dvdP]
    let low := (ns hf i).filter (· < n)
    let high := (ns hf i).filter (n ≤ ·)
    have loweq : prefixNeighbors n a i = low := by
      ext j
      simp only [prefixNeighbors,low,Finset.mem_filter,Finset.mem_range,mem_ns]
      by_cases hj:j < n
      · simp [hj,hh j hj,hh i hi]
      · simp [hj]
    have highmem (j : ℕ) (hj:j∈high) : j∈t := by
      obtain ⟨hn,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hn⟩,hj'⟩
    have cardH : ((Finset.univ : Finset (Fin t.card)).filter (fun u => 1 < (w u).gcd (a i))).card = high.card := by
      apply Finset.card_bij (fun u _ => (e u : ℕ))
      · intro u hu
        obtain ⟨_,hg⟩ := Finset.mem_filter.mp hu
        have hge := (Finset.mem_filter.mp (e u).property).2
        rw [wr] at hg
        exact Finset.mem_filter.mpr ⟨(mem_ns ..).mpr ⟨by omega,hg⟩,hge⟩
      · intro u _ v _ he
        exact e.injective (Subtype.ext he)
      · intro j hj
        let x : t := ⟨j,highmem j hj⟩
        have hx : (e (e.symm x) : ℕ)=j := by simp [x]
        refine ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hx⟩
        rw [wr,hx]
        exact ((mem_ns ..).mp (Finset.mem_filter.mp hj).1).2
    rw [loweq,cardH]
    have z := Finset.card_filter_add_card_filter_not (s:=ns hf i) (fun j => j < n)
    simpa [low,high,not_lt] using z.trans (card_ns hf i)

  · obtain ⟨i,hi,mem⟩ := hit
    let x : t := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, mem⟩, hj⟩⟩
    refine ⟨e.symm x, ?_, ?_⟩
    · simpa [w,x] using Nat.dvd_gcd hr hrP
    · have hx : (e (e.symm x) : ℕ) = j := by simp [x]
      simpa [w,hx] using Nat.gcd_dvd_left (f j) P
private theorem valid_of_compact {n : ℕ} {a : ℕ → ℕ} (hc:PrefixFeasible n a) :
    ∃ f, Valid f ∧ ∀ i, i < n → f i=a i := by
  classical
  obtain ⟨hp,k,_,w,hw,counts⟩ := hc
  let P := (Finset.range n).prod a
  let L := n+k+1
  let B := L+k+2
  let ix : Fin k → ℕ := fun u => L+u.val
  have inj : Function.Injective ix := by intro u v h; apply Fin.ext; dsimp [ix] at h; omega
  let tail := Finset.univ.image ix
  let b : ℕ → ℕ := fun j => if j < n then a j else
    if hj : L ≤ j ∧ j < L+k then w ⟨j-L,by omega⟩ else 1
  have inL : n < L := by dsimp [L]; omega
  have iB : ∀ u, ix u < B := by intro u; dsimp [ix,B]; have := u.isLt; omega
  have ilow : ∀ u, n ≤ ix u := by intro u; dsimp [ix]; omega
  have bp {j:ℕ} (hj:j < n) : b j=a j := by simp [b,hj]
  have bt (u:Fin k) : b (ix u) = w u := by
    have h0 := ilow u
    have h : L ≤ ix u ∧ ix u < L+k := by dsimp [ix]; have := u.isLt; omega
    unfold b
    rw [if_neg (not_lt.mpr h0),dif_pos h]
    congr 1; apply Fin.ext; dsimp [ix]
    omega
  have one {j} (hj:n ≤ j) (ht:j∉tail) : b j=1 := by
    have h : ¬(L ≤ j ∧ j < L+k) := by
      intro ha
      have hj' : j-L < k := by omega
      exact ht (Finset.mem_image.mpr ⟨⟨j-L,hj'⟩,Finset.mem_univ _,by dsimp [ix]; omega⟩)
    simp [b,not_lt.mpr hj,h]
  have hb : ∀ j,B ≤ j → b j=1 := by
    intro j hj
    apply one (by dsimp [B,L] at hj; omega)
    rintro hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact (Nat.not_lt_of_ge hj) (iB u)
  have Ppos : 0<P := Finset.prod_pos (fun i hi => (hp i (Finset.mem_range.mp hi)).1)
  have divP {i} (hi:i < n) : a i∣P := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
  have bpos : ∀ j, 0<b j := by
    intro j
    by_cases hj:j < n
    · exact (bp hj).symm ▸ (hp j hj).1
    by_cases ht:j∈tail
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [bt]; exact (hw u).1
    · simp [one (Nat.le_of_not_gt hj) ht]
  have bmax : ∀ j, b j≤P := by
    intro j
    by_cases hj:j < n
    · rw [bp hj]; exact Nat.le_of_dvd Ppos (divP hj)
    by_cases ht:j∈tail
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [bt]; exact Nat.le_of_dvd Ppos (hw u).2
    · rw [one (Nat.le_of_not_gt hj) ht]; omega
  have bound (i : ℕ) : prefixNeighbors B b i ⊆ Finset.range n ∪ tail := by
    intro j hj
    by_contra h
    have hn : n≤j := by simpa [Finset.mem_range,not_lt] using
      (show j∉Finset.range n from fun hm => h (Finset.mem_union_left _ hm))
    have ht : j∉tail := fun hm => h (Finset.mem_union_right _ hm)
    have bad := (Finset.mem_filter.mp hj).2.2
    simp [one hn ht] at bad
  refine extend_graph n B P b (by dsimp [B]; omega) (by dsimp [B,L]; omega) bpos bmax
      (fun i hi => (bp hi).symm ▸ (hp i hi).2) hb ?_ ?_ ?_ |>.imp ?_
  · intro i hi
    let t := (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))
    have eq : prefixNeighbors B b i = prefixNeighbors n a i ∪ t.image ix := by
      ext j; constructor
      · intro h
        have hj := (Finset.mem_filter.mp h).2
        by_cases hn:j<n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hj.1,
            by simpa [bp hn,bp hi] using hj.2⟩)
        · have ht := (Finset.mem_union.mp (bound i h)).resolve_left (by simpa using hn)
          obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [bt,bp hi] using hj.2⟩,rfl⟩)
      · intro h
        rcases Finset.mem_union.mp h with ho|ht
        · obtain ⟨hjn,hji,hg⟩ := Finset.mem_filter.mp ho
          have hn := Finset.mem_range.mp hjn
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [B,L]; omega),hji,
            by simpa [bp hn,bp hi] using hg⟩
        · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (iB u),by have := ilow u; omega,
            by simpa [bt,bp hi] using (Finset.mem_filter.mp hu).2⟩
    have dis : Disjoint (prefixNeighbors n a i) (t.image ix) := by
      apply Finset.disjoint_left.mpr
      intro j h ht
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      exact (Nat.not_lt_of_ge (ilow u)) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj]
    exact counts i hi
  · intro i hn _
    by_cases ht:i∈tail
    · have cnt := (Finset.card_le_card (bound i)).trans (Finset.card_union_le ..)
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      have htail : tail.card=k := by simp [tail,Finset.card_image_of_injective _ inj]
      rw [htail,Finset.card_range] at cnt
      dsimp [ix,L] at *
      omega
    · simp [prefixNeighbors,one hn ht]
  · refine ⟨B-1,by dsimp [B]; omega,by dsimp [B,L]; omega,?_⟩
    have out : B-1 ∉ tail := by
      rintro h
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
      dsimp [ix,B] at hu; have := u.isLt; omega
    have hn : n ≤ B-1 := by dsimp [B,L]; omega
    have pos : 0 < B-1 := by dsimp [B]; omega
    simpa [prefixNeighbors,one hn out] using pos
  · intro f hf
    exact ⟨hf.1,fun i hi => (hf.2 i hi).trans (bp hi)⟩

private def Feas (m : ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ i < m, 0 < b i ∧ ¬(b i).Prime) ∧
  ∃ k ≤ m*m, ∃ w : Fin k → ℕ,
    (∀ u, 0 < w u ∧ w u ∣ (Finset.range m).prod b) ∧
    ∀ i < m, ((Finset.range m).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card +
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (b i))).card = i

private def putE (b : ℕ → ℕ) (i v j : ℕ) : ℕ := if j = i then v else b j

private theorem one_lt_gcd_iff' {x y : ℕ} (hx : 0 < x) :
    1 < x.gcd y ↔ ∃ s, s.Prime ∧ s ∣ x ∧ s ∣ y := by
  constructor
  · intro h
    obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show x.gcd y ≠ 1 by omega)
    exact ⟨s, hs, hsd.trans (Nat.gcd_dvd_left _ _), hsd.trans (Nat.gcd_dvd_right _ _)⟩
  · rintro ⟨s, hs, h1, h2⟩
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h1 h2)
    exact lt_of_lt_of_le hs.one_lt this

private theorem card_filter_append {k e : ℕ} (w : Fin k → ℕ) (c : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin (k + e))).filter
      (fun u => P (Fin.append w (fun _ : Fin e => c) u))).card =
    ((Finset.univ : Finset (Fin k)).filter (fun u => P (w u))).card +
      (if P c then e else 0) := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  split_ifs <;> simp

private theorem prod_put (a : ℕ → ℕ) (n v : ℕ) :
    (Finset.range (n+1)).prod (putE a n v) = (Finset.range n).prod a * v := by
  rw [Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ n := (Finset.mem_range.1 hj).ne
    simp [putE, this]
  · simp [putE]

private theorem extend_with_hit {n : ℕ} {a : ℕ → ℕ} {t r p : ℕ}
    (hpa : ∀ l < n, 0 < a l ∧ ¬ (a l).Prime)
    (ht : t < n) (hr : r.Prime) (hp : p.Prime) (hrt : r ∣ a t)
    (hpfree : ∀ l < n, ¬ p ∣ a l)
    {k : ℕ} (hk : k ≤ n*n) (w : Fin k → ℕ)
    (hw : ∀ u, 0 < w u ∧ w u ∣ (Finset.range n).prod a)
    (hcount : ∀ i < n, ((Finset.range n).filter (fun j => j ≠ i ∧ 1 < (a j).gcd (a i))).card +
       ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))).card = i)
    (u0 : Fin k) (hru0 : r ∣ w u0) (separate : ∀ l < n, r ∣ a l → ∀ s, s.Prime → s ∣ a l → s ∣ w u0 → s = r) :
    Feas (n+1) (putE a n (r*p)) := by
  classical
  have hpos : ∀ l < n, 0 < a l := fun l hl => (hpa l hl).1
  have hw0 : w u0 ≠ 0 := (hw u0).1.ne'
  set cc := ordCompl[r] (w u0) with hcc
  have hcpos : 0 < cc := Nat.ordCompl_pos r hw0
  have hcdvd : cc ∣ w u0 := Nat.ordCompl_dvd _ _
  have hrc : ¬ r ∣ cc := Nat.not_dvd_ordCompl hr hw0
  have hcs : ∀ s, s.Prime → s ≠ r → (s ∣ cc ↔ s ∣ w u0) := by
    intro s hs hsr
    refine ⟨fun h => h.trans hcdvd, fun h => ?_⟩
    have := Nat.ordProj_mul_ordCompl_eq_self (w u0) r
    rw [← this] at h
    rcases (Nat.Prime.dvd_mul hs).1 h with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hr).1 (hs.dvd_of_dvd_pow h')) hsr
    · exact h'
  set w1 : Fin k → ℕ := Function.update w u0 cc with hw1
  have hw1pos : ∀ u, 0 < w1 u := by
    intro u; by_cases h : u = u0
    · subst h; simp [w1, hcpos]
    · simp [w1, h, (hw u).1]
  have hw1dvd : ∀ u, w1 u ∣ (Finset.range n).prod a := by
    intro u; by_cases h : u = u0
    · subst h; simp only [w1, Function.update_self]; exact hcdvd.trans (hw _).2
    · simp only [w1, Function.update_of_ne h]; exact (hw u).2
  have hpprod : ¬ p ∣ (Finset.range n).prod a := by
    intro h
    obtain ⟨l, hl, hpl⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    exact hpfree l (Finset.mem_range.1 hl) hpl
  have hw1other : ∀ l < n, ¬ r ∣ a l → ∀ u, (1 < (w1 u).gcd (a l) ↔ 1 < (w u).gcd (a l)) := by
    intro l hl hrl u
    by_cases h : u = u0
    · subst h
      simp only [w1, Function.update_self]
      rw [one_lt_gcd_iff' hcpos, one_lt_gcd_iff' (hw _).1]
      constructor
      · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, hs, h1.trans hcdvd, h2⟩
      · rintro ⟨s, hs, h1, h2⟩
        have hsr : s ≠ r := by rintro rfl; exact hrl h2
        exact ⟨s, hs, (hcs s hs hsr).2 h1, h2⟩
    · simp [w1, h]
  have hu0mem : ∀ l < n, r ∣ a l →
      u0 ∈ (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a l)) := by
    intro l hl hrl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (one_lt_gcd_iff' (hw u0).1).2 ⟨r, hr, hru0, hrl⟩
  have hw1own : ∀ l < n, r ∣ a l →
      (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (a l)) =
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a l))).erase u0 := by
    intro l hl hrl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : u = u0
    · subst h
      simp only [w1, Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
      by_contra hlt; push Not at hlt
      obtain ⟨s, hs, h1, h2⟩ := (one_lt_gcd_iff' hcpos).1 hlt
      exact hrc ((separate l hl hrl s hs h2 (h1.trans hcdvd)) ▸ h1)
    · simp [w1, h]
  have hgrp : ∀ l < n, (1 < (r*p).gcd (a l) ↔ r ∣ a l) := by
    intro l hl
    rw [one_lt_gcd_iff' (Nat.mul_pos hr.pos hp.pos)]
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      rcases (Nat.Prime.dvd_mul hs).1 h1 with h' | h'
      · rwa [(Nat.prime_dvd_prime_iff_eq hs hr).1 h'] at h2
      · rw [(Nat.prime_dvd_prime_iff_eq hs hp).1 h'] at h2
        exact absurd h2 (hpfree l hl)
    · intro h; exact ⟨r, hr, dvd_mul_right _ _, h⟩
  set Tset := (Finset.range n).filter (fun j => r ∣ a j) with hTset
  set T := (Finset.univ : Finset (Fin k)).filter (fun u => r ∣ w1 u) with hT
  have hbound : Tset.card + T.card ≤ t := by
    have hct := hcount t ht
    have hA : Tset.erase t ⊆ (Finset.range n).filter (fun j => j ≠ t ∧ 1 < (a j).gcd (a t)) := by
      intro j hj
      simp only [Finset.mem_erase, hTset, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.2.1, hj.1, (one_lt_gcd_iff' (hpos j hj.2.1)).2 ⟨r, hr, hj.2.2, hrt⟩⟩
    have htT : t ∈ Tset := by simp [hTset, ht, hrt]
    have c1 := Finset.card_le_card hA
    rw [Finset.card_erase_of_mem htT] at c1
    have hB : T ⊆ (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (a t)) := by
      intro u hu
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (one_lt_gcd_iff' (hw1pos u)).2 ⟨r, hr, hu, hrt⟩
    have c2 := Finset.card_le_card hB
    rw [hw1own t ht hrt, Finset.card_erase_of_mem (hu0mem t ht hrt)] at c2
    have c3 : 1 ≤ ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a t))).card :=
      Finset.card_pos.2 ⟨u0, hu0mem t ht hrt⟩
    have c4 : 1 ≤ Tset.card := Finset.card_pos.2 ⟨t, htT⟩
    omega
  set e := n - Tset.card - T.card with he
  refine ⟨?_, k + e, ?_, Fin.append w1 (fun _ : Fin e => p), ?_, ?_⟩
  · intro l hl
    by_cases hln : l = n
    · subst hln
      simp only [putE, if_true]
      exact ⟨Nat.mul_pos hr.pos hp.pos, Nat.not_prime_mul hr.ne_one hp.ne_one⟩
    · have : l < n := by omega
      simp only [putE, hln, if_false]
      exact hpa l this
  · have : e ≤ n := by omega
    nlinarith
  · intro u
    rw [prod_put]
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u
    · simp only [Fin.append_left]
      exact ⟨hw1pos u, (hw1dvd u).trans (dvd_mul_right _ _)⟩
    · simp only [Fin.append_right]
      exact ⟨hp.pos, (dvd_mul_left p r).trans (dvd_mul_left _ _)⟩
  · intro l hl
    rw [card_filter_append w1 p (fun x => 1 < x.gcd (putE a n (r*p) l))]
    by_cases hln : l = n
    · subst hln
      have hput : putE a l (r*p) l = r*p := by simp [putE]
      rw [hput]
      have hP : (Finset.range (l+1)).filter
          (fun j => j ≠ l ∧ 1 < (putE a l (r*p) j).gcd (r*p)) = Tset := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, hTset]
        constructor
        · rintro ⟨hj, hjl, hg⟩
          have hjl' : x < l := by omega
          have : putE a l (r*p) x = a x := by simp [putE, hjl]
          rw [this, Nat.gcd_comm] at hg
          exact ⟨hjl', (hgrp x hjl').1 hg⟩
        · rintro ⟨hx, hrx⟩
          refine ⟨by omega, hx.ne, ?_⟩
          have : putE a l (r*p) x = a x := by simp [putE, hx.ne]
          rw [this, Nat.gcd_comm]
          exact (hgrp x hx).2 hrx
      have hL : (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (r*p)) = T := by
        rw [hT]
        apply Finset.filter_congr
        intro u _
        rw [one_lt_gcd_iff' (hw1pos u)]
        constructor
        · rintro ⟨s, hs, h1, h2⟩
          rcases (Nat.Prime.dvd_mul hs).1 h2 with h' | h'
          · rwa [(Nat.prime_dvd_prime_iff_eq hs hr).1 h'] at h1
          · rw [(Nat.prime_dvd_prime_iff_eq hs hp).1 h'] at h1
            exact absurd ((h1).trans (hw1dvd u)) hpprod
        · intro h; exact ⟨r, hr, h, dvd_mul_right _ _⟩
      have hgp : 1 < p.gcd (r*p) := by
        rw [Nat.gcd_eq_left (dvd_mul_left p r)]; exact hp.one_lt
      rw [hP, hL, if_pos hgp]
      omega
    · have hl' : l < n := by omega
      have hput : putE a n (r*p) l = a l := by simp [putE, hln]
      rw [hput]
      have hcop : ¬ 1 < p.gcd (a l) := by
        rw [Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).2 (hpfree l hl'))]
        omega
      rw [if_neg hcop]
      have hP : ((Finset.range (n+1)).filter
          (fun j => j ≠ l ∧ 1 < (putE a n (r*p) j).gcd (a l))).card =
          ((Finset.range n).filter (fun j => j ≠ l ∧ 1 < (a j).gcd (a l))).card +
            (if r ∣ a l then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hcg : (Finset.range n).filter (fun j => j ≠ l ∧ 1 < (putE a n (r*p) j).gcd (a l)) =
            (Finset.range n).filter (fun j => j ≠ l ∧ 1 < (a j).gcd (a l)) := by
          apply Finset.filter_congr
          intro j hj
          have : putE a n (r*p) j = a j := by simp [putE, (Finset.mem_range.1 hj).ne]
          rw [this]
        have hnn : n ∉ (Finset.range n).filter (fun j => j ≠ l ∧ 1 < (a j).gcd (a l)) := by
          simp
        have hpn : putE a n (r*p) n = r*p := by simp [putE]
        rw [hcg, hpn]
        by_cases hrl : r ∣ a l
        · have hc : n ≠ l ∧ 1 < (r*p).gcd (a l) := ⟨fun h => hln h.symm, (hgrp l hl').2 hrl⟩
          rw [if_pos hc, Finset.card_insert_of_notMem hnn, if_pos hrl]
        · have hc : ¬ (n ≠ l ∧ 1 < (r*p).gcd (a l)) := fun h => hrl ((hgrp l hl').1 h.2)
          rw [if_neg hc, if_neg hrl, Nat.add_zero]
      rw [hP]
      have hcl := hcount l hl'
      by_cases hrl : r ∣ a l
      · rw [hw1own l hl' hrl, Finset.card_erase_of_mem (hu0mem l hl' hrl), if_pos hrl]
        have h1 : 1 ≤ ((Finset.univ : Finset (Fin k)).filter
            (fun u => 1 < (w u).gcd (a l))).card :=
          Finset.card_pos.2 ⟨u0, hu0mem l hl' hrl⟩
        omega
      · have hcg : (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (a l)) =
            (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a l)) :=
          Finset.filter_congr (fun u _ => hw1other l hl' hrl u)
        rw [hcg, if_neg hrl]
        omega


theorem singleton_exchange (f : ℕ → ℕ) (n j r p : ℕ) (hf : Valid f)
    (hj : n ≤ j) (hr : r.Prime) (hp : p.Prime) (owner : ∃ i < n, r ∣ f i)
    (fresh : ∀ i < n, ¬ p ∣ f i) (hrj : r ∣ f j)
    (separate : ∀ i < n, r ∣ f i → ∀ q, q.Prime → q ∣ f i → q ∣ f j → q = r) :
    ∃ g, Valid g ∧ (∀ i < n, g i = f i) ∧ g n = r*p := by
  obtain ⟨i,hi,hri⟩ := owner
  have hit : j ∈ ns hf i := (mem_ns ..).mpr ⟨by omega,
    hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hf.1 j).1) (Nat.dvd_gcd hrj hri))⟩
  obtain ⟨k,hk,w,hw,hc,u,hu,hu'⟩ := compact_with_hit hf (fun l (_ : l<n) => rfl) hj hrj
    (hri.trans (Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hi))) ⟨i,hi,hit⟩
  obtain ⟨g,hg,hga⟩ := valid_of_compact (extend_with_hit (fun l _ => hf.1 l)
    hi hr hp hri fresh hk w hw hc u hu (fun l hl hrl q hq hqi hqu =>
      separate l hl hrl q hq hqi (hqu.trans hu')))
  exact ⟨g,hg,fun l hl => by simpa [putE,hl.ne] using hga l (by omega), by simpa [putE] using hga n (by omega)⟩


end PrimeSquareExchange

theorem OMA.solution : OMA.R_oeis_a395970_R3.H1 := PrimeSquareExchange.singleton_exchange
