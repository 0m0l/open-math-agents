import OMAStatements.S_oeis_a369818

namespace OMA.X_oeis_a369818



open Finset Multiset

private def NoRelation (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d : ℕ → ℤ,
    (∑ x ∈ S, max (d x) 0) ≤ n →
    (∑ x ∈ S, max (-d x) 0) ≤ n →
    (∑ x ∈ S, d x * x) = 0 →
    ∀ x ∈ S, d x = 0

private def padded (n : ℕ) (S : Finset ℕ) (d : ℕ → ℤ) : Multiset ℕ :=
  let t := ∑ x ∈ S, Multiset.replicate (d x).toNat x
  Multiset.replicate (n - t.card) 0 + t

private lemma card_count (S : Finset ℕ) (d : ℕ → ℤ) :
    (∑ x ∈ S, Multiset.replicate (d x).toNat x).card =
      ∑ x ∈ S, (d x).toNat := by
  change Multiset.cardHom (∑ x ∈ S, Multiset.replicate (d x).toNat x) = _
  rw [map_sum]
  simp [Multiset.cardHom]

private lemma casts_count (a : ℤ) : (a.toNat : ℤ) = max a 0 := by omega

private lemma card_padded {n : ℕ} {S : Finset ℕ} {d : ℕ → ℤ}
    (hd : ∑ x ∈ S, max (d x) 0 ≤ (n : ℤ)) : (padded n S d).card = n := by
  unfold padded
  dsimp only
  rw [Multiset.card_add, Multiset.card_replicate]
  have h : (∑ x ∈ S, Multiset.replicate (d x).toNat x).card ≤ n := by
    rw [card_count]
    exact_mod_cast (show ((∑ x ∈ S, (d x).toNat : ℕ) : ℤ) ≤ n by
      push_cast
      simpa only [casts_count] using hd)
  omega

private lemma mem_padded {n : ℕ} {S : Finset ℕ} {d : ℕ → ℤ} {x : ℕ}
    (hx : x ∈ padded n S d) : x ∈ insert 0 S := by
  dsimp [padded] at hx
  rcases Multiset.mem_add.mp hx with h | h
  · have he := Multiset.eq_of_mem_replicate h
    simp [he]
  · obtain ⟨i,hi,he⟩ := Multiset.mem_sum.mp h
    exact Finset.mem_insert_of_mem (Multiset.eq_of_mem_replicate he ▸ hi)

private lemma count_padded (n : ℕ) {S : Finset ℕ} (d : ℕ → ℤ) {x : ℕ}
    (h0 : x ≠ 0) (hx : x ∈ S) :
    (padded n S d).count x = (d x).toNat := by
  unfold padded
  dsimp only
  rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm h0), zero_add]
  change Multiset.countAddMonoidHom x (∑ j ∈ S, Multiset.replicate (d j).toNat j) = _
  rw [map_sum]
  simp [Multiset.count_replicate, Finset.sum_ite_eq', hx]

private lemma sum_padded (n : ℕ) (S : Finset ℕ) (d : ℕ → ℤ) :
    (padded n S d).sum = ∑ x ∈ S, (d x).toNat * x := by
  unfold padded
  dsimp only
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add]
  change Multiset.sumAddMonoidHom (∑ x ∈ S, Multiset.replicate (d x).toNat x) = _
  rw [map_sum]
  simp [Multiset.sumAddMonoidHom, Multiset.sum_replicate]


private lemma noRelation_iff (n : ℕ) (S : Finset ℕ) (h0 : 0 ∉ S) :
    NoRelation n S ↔
      ∀ s t : Multiset ℕ, s.card = n → t.card = n →
        (∀ x ∈ s, x ∈ insert 0 S) → (∀ x ∈ t, x ∈ insert 0 S) → s.sum = t.sum → s = t := by
  constructor
  · intro hn s t hsc htc hs ht hsum
    let d (x : ℕ) : ℤ := (s.count x : ℤ) - t.count x
    have cS : ∑ x ∈ insert 0 S, (s.count x : ℤ) = n := by
      exact_mod_cast (Multiset.sum_count_eq_card hs).trans hsc
    have cT : ∑ x ∈ insert 0 S, (t.count x : ℤ) = n := by
      exact_mod_cast (Multiset.sum_count_eq_card ht).trans htc
    have wp (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ insert 0 S) :
        ∑ x ∈ S, (m.count x : ℤ) * x = m.sum := by
      suffices h : ∑ x ∈ insert 0 S, m.count x * x = m.sum by
        rw [Finset.sum_insert h0, mul_zero, zero_add] at h
        exact_mod_cast h
      calc
        _ = ∑ x ∈ m.toFinset, m.count x * x := by
          apply Eq.symm
          apply Finset.sum_subset (fun x hx => hm x (Multiset.mem_toFinset.mp hx))
          intro x _ hxm
          have he : m.count x = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hxm)
          simp [he]
        _ = m.sum := by
          simpa [Multiset.map_id', nsmul_eq_mul] using
            (Finset.sum_multiset_map_count m (fun x => x)).symm
    have hp : (∑ x ∈ S, max (d x) 0) ≤ (n : ℤ) := by
      rw [Finset.sum_insert h0] at cS
      apply le_trans (Finset.sum_le_sum (fun i _ => show max (d i) 0 ≤ (s.count i : ℤ) by
        dsimp [d]; omega))
      omega
    have hq : (∑ x ∈ S, max (-d x) 0) ≤ (n : ℤ) := by
      rw [Finset.sum_insert h0] at cT
      apply le_trans (Finset.sum_le_sum (fun i _ => show max (-d i) 0 ≤ (t.count i : ℤ) by
        dsimp [d]; omega))
      omega
    have he : ∑ x ∈ S, d x * x = 0 := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, wp s hs, wp t ht, hsum, sub_self]
    have hd := hn d hp hq he
    have equal (x : ℕ) (hx : x ∈ S) : s.count x = t.count x := by
      have he := hd x hx
      dsimp [d] at he
      omega
    apply Multiset.ext.mpr
    intro x
    rcases eq_or_ne x 0 with rfl | hne
    · rw [Finset.sum_insert h0] at cS cT
      have es : (∑ y ∈ S, (s.count y : ℤ)) = ∑ y ∈ S, (t.count y : ℤ) :=
        Finset.sum_congr rfl (fun y hy => by rw [equal y hy])
      omega
    · by_cases hx : x ∈ S
      · exact equal x hx
      · have h' : x ∉ insert 0 S := by simp [hne,hx]
        rw [Multiset.count_eq_zero_of_notMem (fun h => h' (hs x h)),
            Multiset.count_eq_zero_of_notMem (fun h => h' (ht x h))]
  · intro hb d hp hn he x hx
    have eqs : (padded n S d).sum = (padded n S (fun y => -d y)).sum := by
      rw [sum_padded, sum_padded]
      zify
      simp only [casts_count]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      convert he using 1
      apply Finset.sum_congr rfl
      intro y _
      have hh : max (d y) 0 - max (-d y) 0 = d y := by omega
      rw [← sub_mul, hh]
    have heq := hb _ _ (card_padded hp) (card_padded (d := fun y => -d y) hn)
      (fun _ => mem_padded) (fun _ => mem_padded) eqs
    have hc := congrArg (Multiset.count x) heq
    rw [count_padded n d (ne_of_mem_of_not_mem hx h0) hx,
        count_padded n (fun y => -d y) (ne_of_mem_of_not_mem hx h0) hx] at hc
    omega


private def Obstruction (n : ℕ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ q : ℤ, ∃ d : ℕ → ℤ, 0 < q ∧
    (∑ x ∈ S, max (d x) 0) ≤ n ∧
    (∑ x ∈ S, max (-d x) 0) + q ≤ n ∧
    (∑ x ∈ S, d x * x) = q * k

private lemma noRelation_insert {n k : ℕ} {S : Finset ℕ} {hk : k ∉ S}
    (hS : NoRelation n S) :
    NoRelation n (insert k S) ↔ ¬ Obstruction n S k := by
  constructor
  · intro h ⟨q,d,hq,hp,hm,he⟩
    let e (x : ℕ) := if x = k then -q else d x
    have drop (f : ℤ → ℤ) : (∑ x ∈ S, f (e x)) = ∑ x ∈ S, f (d x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have heq : x ≠ k := fun h => hk (h ▸ hx)
      simp [e,heq]
    have drop' : (∑ x ∈ S, e x * x) = ∑ x ∈ S, d x * x := by
      apply Finset.sum_congr rfl
      intro x hx
      have heq : x ≠ k := fun h => hk (h ▸ hx)
      simp [e,heq]
    have hi := h e
    simp only [Finset.sum_insert hk] at hi
    rw [drop (fun y => max y 0), drop (fun y => max (-y) 0), drop'] at hi
    simp only [e, if_pos rfl, max_eq_right (show -q ≤ 0 by omega),
      neg_neg, max_eq_left hq.le, zero_add, neg_mul] at hi
    have H := hi hp (by omega) (by omega) k (Finset.mem_insert_self _ _)
    simp [hq.ne'] at H
  · intro h d hp hm he
    simp only [Finset.sum_insert hk] at hp hm he
    have hz : d k = 0 := by
      by_contra H
      rcases lt_or_gt_of_ne H with H | H
      · apply h
        refine ⟨-d k,d,by omega,?_,?_,?_⟩
        · have := le_max_right (d k) 0
          omega
        · rw [max_eq_left (by omega : 0 ≤ -d k)] at hm
          omega
        · rw [neg_mul]
          omega
      · apply h
        refine ⟨d k,fun x => -d x,H,?_,?_,?_⟩
        · simpa [max_eq_right (show -d k ≤ 0 by omega)] using hm
        · rw [max_eq_left H.le] at hp
          simp only [neg_neg]
          omega
        · simp only [neg_mul, Finset.sum_neg_distrib]
          omega
    rw [hz] at hp hm he
    simp only [neg_zero, max_self, zero_add, zero_mul] at hp hm he
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · exact hS d hp hm he x hx



private def B (n : ℤ) : ℤ := n + 1
private def C (n : ℤ) : ℤ := n * B n + 1
private def D (n h j : ℤ) : ℤ := h * C n - (h - 1) * B n + j
private def digits3 (n s u v : ℤ) : ℤ := s * C n + u * B n + v
private def digits4 (n h j r s u v : ℤ) : ℤ := r * D n h j + digits3 n s u v

private def Lex3 (a b c x y z : ℤ) : Prop :=
  a < x ∨ (a = x ∧ (b < y ∨ (b = y ∧ c < z)))

private def Lex4 (r s u v R S U V : ℤ) : Prop :=
  r < R ∨ (r = R ∧ Lex3 s u v S U V)

private def Canonical (n u v : ℤ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u ≤ n ∧ v ≤ n ∧ (u = n → v = 0)

private lemma B_pos {n : ℤ} (hn : 0 ≤ n) : 0 < B n := by unfold B; omega
private lemma C_pos {n : ℤ} (hn : 0 ≤ n) : 0 < C n := by
  unfold C
  have := mul_nonneg hn (B_pos hn).le
  omega

private lemma tail_bounds {n u v : ℤ} (hc : Canonical n u v) :
    0 ≤ u * B n + v ∧ u * B n + v < C n := by
  obtain ⟨hu,hv,hU,hV,hUV⟩ := hc
  have hB := B_pos (hu.trans hU)
  constructor
  · exact add_nonneg (mul_nonneg hu hB.le) hv
  · unfold C
    rcases eq_or_lt_of_le hU with h | h
    · rw [h, hUV h]; omega
    · have hm := mul_le_mul_of_nonneg_right (show u + 1 ≤ n by omega) hB.le
      rw [add_mul, one_mul] at hm
      unfold B at hB hm ⊢
      omega

private lemma lex3_iff {n s u v S U V : ℤ}
    (h : Canonical n u v) (H : Canonical n U V) :
    Lex3 s u v S U V ↔ digits3 n s u v < digits3 n S U V := by
  have hC := C_pos (h.1.trans h.2.2.1)
  have hB := B_pos (h.1.trans h.2.2.1)
  have hb := tail_bounds h
  have hB' := tail_bounds H
  unfold Lex3 digits3
  have stepS {a b : ℤ} (h : a < b) : a * C n + C n ≤ b * C n := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) hC.le
  have stepU {a b : ℤ} (h : a < b) : a * B n + B n ≤ b * B n := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) hB.le
  have hv := h.2.1
  have hV := H.2.1
  have hv' : v < B n := by have := h.2.2.2.1; unfold B; omega
  have hV' : V < B n := by have := H.2.2.2.1; unfold B; omega
  constructor
  · rintro (hs | ⟨rfl, hu | ⟨rfl,hv⟩⟩)
    · have := stepS hs
      omega
    · have := stepU hu
      omega
    · omega
  · intro he
    rcases lt_trichotomy s S with hs | rfl | hs
    · exact Or.inl hs
    · right
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy u U with hu | rfl | hu
      · exact Or.inl hu
      · exact Or.inr ⟨rfl, by omega⟩
      · have := stepU hu
        omega
    · have := stepS hs
      omega

private lemma lex4_of_lt {n h j r s u v R S U V : ℤ}
    (hD : 0 < D n h j) (huv : Canonical n u v) (hUV : Canonical n U V)
    (ht : 0 ≤ digits3 n s u v) (_htD : digits3 n s u v < D n h j)
    (_hT : 0 ≤ digits3 n S U V) (hTD : digits3 n S U V < D n h j)
    (he : digits4 n h j r s u v < digits4 n h j R S U V) :
    Lex4 r s u v R S U V := by
  unfold Lex4 digits4 at *
  rcases lt_trichotomy r R with h | rfl | h
  · exact Or.inl h
  · exact Or.inr ⟨rfl, (lex3_iff huv hUV).mpr (by omega)⟩
  · have aux := mul_le_mul_of_nonneg_right (show R + 1 ≤ r by omega) hD.le
    rw [add_mul, one_mul] at aux
    omega

private lemma D_digits (n h j : ℤ) :
    D n h j = digits3 n (h - 1) (n - h + 1) (j + 1) := by
  unfold D digits3 C B
  ring

private lemma divmod3 {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    ∃ s u v : ℤ, 0 ≤ s ∧ Canonical n u v ∧ k = digits3 n s u v := by
  let s := k / C n
  let w := k % C n
  let u := w / B n
  let v := w % B n
  have hB := B_pos hn
  have hC := C_pos hn
  have hw0 : 0 ≤ w := Int.emod_nonneg _ hC.ne'
  have hwC : w < C n := Int.emod_lt_of_pos _ hC
  have hv0 : 0 ≤ v := Int.emod_nonneg _ hB.ne'
  have hvB : v < B n := Int.emod_lt_of_pos _ hB
  have hw : u * B n + v = w := by
    simpa only [u,v,mul_comm] using Int.mul_ediv_add_emod w (B n)
  have hk' : s * C n + w = k := by
    simpa only [s,w,mul_comm] using Int.mul_ediv_add_emod k (C n)
  have hu0 : 0 ≤ u := Int.ediv_nonneg hw0 hB.le
  have huN : u ≤ n := by
    by_contra! H
    have hmul := mul_le_mul_of_nonneg_right (show n+1 ≤ u by omega) hB.le
    rw [add_mul, one_mul] at hmul
    unfold C at hwC
    omega
  refine ⟨s,u,v,Int.ediv_nonneg hk hC.le,⟨hu0,hv0,huN,by unfold B at hvB; omega,?_⟩,?_⟩
  · intro he
    unfold C at hwC
    rw [he] at hw
    omega
  · unfold digits3
    omega

private lemma divmod4 {n h j k : ℤ} (hn : 0 ≤ n) (hD : 0 < D n h j) (hk : D n h j ≤ k) :
    ∃ r s u v : ℤ, 1 ≤ r ∧ 0 ≤ s ∧ Canonical n u v ∧
      0 ≤ digits3 n s u v ∧ digits3 n s u v < D n h j ∧ k = digits4 n h j r s u v := by
  let r := k / D n h j
  let w := k % D n h j
  have hw0 : 0 ≤ w := Int.emod_nonneg _ hD.ne'
  obtain ⟨s,u,v,hs,hC,hw⟩ := divmod3 hn hw0
  have kr : r * D n h j + w = k := by
    simpa only [r,w,mul_comm] using Int.mul_ediv_add_emod k (D n h j)
  have hwD : w < D n h j := Int.emod_lt_of_pos _ hD
  have hr : 1 ≤ r := (Int.le_ediv_iff_mul_le hD).2 (by simpa using hk)
  refine ⟨r,s,u,v,hr,hs,hC,by omega,by omega,?_⟩
  unfold digits4
  omega



private def Fits (n q a b c d : ℤ) : Prop :=
  max a 0 + max b 0 + max c 0 + max d 0 ≤ n ∧
  max (-a) 0 + max (-b) 0 + max (-c) 0 + max (-d) 0 + q ≤ n

private lemma weight_le (a x M : ℤ) (hx : 0 ≤ x) (hM : x ≤ M) :
    a*x ≤ max a 0 * M := by
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hx).trans
    (mul_le_mul_of_nonneg_left hM (le_max_right _ _))

private lemma weighted_bound {n q a b c d x y z w M : ℤ} (hq : 0 ≤ q)
    (h : Fits n q a b c d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hxM : x ≤ M) (hyM : y ≤ M) (hzM : z ≤ M) (hwM : w ≤ M) :
    -(n*M) ≤ a*x + b*y + c*z + d*w ∧ a*x + b*y + c*z + d*w ≤ n*M := by
  have hM : 0 ≤ M := hx.trans hxM
  have upper {a b c d : ℤ} (h : max a 0 + max b 0 + max c 0 + max d 0 ≤ n) :
      a*x + b*y + c*z + d*w ≤ n*M := by
    have hm := mul_le_mul_of_nonneg_right h hM
    simp only [add_mul] at hm
    have h1 := weight_le a x M hx hxM
    have h2 := weight_le b y M hy hyM
    have h3 := weight_le c z M hz hzM
    have h4 := weight_le d w M hw hwM
    omega
  have hlo := upper (a := -a) (b := -b) (c := -c) (d := -d) (by have := h.2; omega)
  simp only [neg_mul] at hlo
  exact ⟨by omega,upper h.1⟩

private lemma fits_bounds {n q a b c d : ℤ} (hq : 0 ≤ q) (hf : Fits n q a b c d) :
    -n ≤ a ∧ a ≤ n ∧ -n ≤ b ∧ b ≤ n ∧ -n ≤ c ∧ c ≤ n ∧ -n ≤ d ∧ d ≤ n := by
  obtain ⟨hp,hn⟩ := hf
  have p1 := le_max_left a 0
  have p2 := le_max_left b 0
  have p3 := le_max_left c 0
  have p4 := le_max_left d 0
  have n1 := le_max_left (-a) 0
  have n2 := le_max_left (-b) 0
  have n3 := le_max_left (-c) 0
  have n4 := le_max_left (-d) 0
  have p10 := le_max_right a 0
  have p20 := le_max_right b 0
  have p30 := le_max_right c 0
  have p40 := le_max_right d 0
  have n10 := le_max_right (-a) 0
  have n20 := le_max_right (-b) 0
  have n30 := le_max_right (-c) 0
  have n40 := le_max_right (-d) 0
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- When putting a zero weight at the end, discarding a coefficient can only help the budgets. -/
private lemma fits_drop {n q a b c d : ℤ} (hf : Fits n q a b c d) : Fits n q a b c 0 :=
  ⟨by simpa using hf.1.trans' (le_add_of_nonneg_right (le_max_right d 0)),
   by
     have h := le_max_right (-d) 0
     have h' := hf.2
     simpa using (show max (-a) 0 + max (-b) 0 + max (-c) 0 + q ≤ n by omega)⟩

/-- The carries are relative to the mixed-radix expansion. -/
private def FitsShift (n h j r s u v a b c : ℤ) : Prop :=
  Fits n 1 (v-a*j-b-c*(n+1)) (u+a*(h-1)-b*n+c) (s-a*h+b) (r+a)

/-- A finite partition of the mixed-radix digit inequalities into valid carry choices. -/
private structure CarryCoverage : Prop where
  residue0 : ∀ (m r s u v : ℤ)
        (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (hU : u ≤ 6*m+0) (hV : v ≤ 6*m+0) (hUV : u = 6*m+0 → v = 0)
        (hD : Lex3 s u v (3*m+1-1) (6*m+0-(3*m+1)+1) (3*m+0+1)) (hE : Lex4 r s u v (4*m) (m) (m) (m+1)) ,
          ∃ a b c : ℤ, FitsShift (6*m+0) (3*m+1) (3*m+0) r s u v a b c
  residue1 : ∀ (m r s u v : ℤ)
        (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (hU : u ≤ 6*m+1) (hV : v ≤ 6*m+1) (hUV : u = 6*m+1 → v = 0)
        (hD : Lex3 s u v (3*m+2-1) (6*m+1-(3*m+2)+1) (3*m+0+1)) (hE : Lex4 r s u v (4*m) (m+1) (m) (5*m+2)) ,
          ∃ a b c : ℤ, FitsShift (6*m+1) (3*m+2) (3*m+0) r s u v a b c
  residue2 : ∀ (m r s u v : ℤ)
        (hm : 0 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (hU : u ≤ 6*m+2) (hV : v ≤ 6*m+2) (hUV : u = 6*m+2 → v = 0)
        (hD : Lex3 s u v (3*m+2-1) (6*m+2-(3*m+2)+1) (3*m+1+1)) (hE : Lex4 r s u v (4*m+1) (m+1) (m) (m+1)) ,
          ∃ a b c : ℤ, FitsShift (6*m+2) (3*m+2) (3*m+1) r s u v a b c
  residue3 : ∀ (m r s u v : ℤ)
        (hm : 0 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (hU : u ≤ 6*m+3) (hV : v ≤ 6*m+3) (hUV : u = 6*m+3 → v = 0)
        (hD : Lex3 s u v (3*m+3-1) (6*m+3-(3*m+3)+1) (3*m+1+1)) (hE : Lex4 r s u v (4*m+2) (m) (m+1) (5*m+3)) ,
          ∃ a b c : ℤ, FitsShift (6*m+3) (3*m+3) (3*m+1) r s u v a b c
  residue4 : ∀ (m r s u v : ℤ)
        (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (hU : u ≤ 6*m+4) (hV : v ≤ 6*m+4) (hUV : u = 6*m+4 → v = 0)
        (hD : Lex3 s u v (3*m+3-1) (6*m+4-(3*m+3)+1) (3*m+2+1)) (hE : Lex4 r s u v (4*m+3) (m) (m+1) (m+2)) ,
          ∃ a b c : ℤ, FitsShift (6*m+4) (3*m+3) (3*m+2) r s u v a b c
  residue5 : ∀ (m r s u v : ℤ)
        (hm : 0 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (hU : u ≤ 6*m+5) (hV : v ≤ 6*m+5) (hUV : u = 6*m+5 → v = 0)
        (hD : Lex3 s u v (3*m+4-1) (6*m+5-(3*m+4)+1) (3*m+2+1)) (hE : Lex4 r s u v (4*m+3) (m+1) (m+1) (5*m+5)) ,
          ∃ a b c : ℤ, FitsShift (6*m+5) (3*m+4) (3*m+2) r s u v a b c

set_option maxHeartbeats 20000000 in
private lemma carry_coverage : CarryCoverage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m r s u v hm hr hs hu hv hU hV hUV hD hE
    unfold Lex4 Lex3 at *
    by_cases h0 : 2 ≤ u + v
    · by_cases h1 : 2 ≤ s + v
      · by_cases h2 : 1 ≤ s + u
        · by_cases h3 : r + s + u + v ≤ 6*m
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 2 ≤ s + u + v
            · by_cases h5 : 2 ≤ v
              · by_cases h6 : 1 ≤ u
                · by_cases h7 : r + u + v ≤ 12*m
                  · by_cases h8 : r + v ≤ 9*m
                    · by_cases h9 : r + u + 1 ≤ 9*m
                      · refine ⟨1, 1, 0, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : r + s + v ≤ 6*m
                        · refine ⟨0, 1, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · by_cases h11 : 6*m + 2 ≤ u + v
                          · by_cases h12 : 6*m ≤ s + u
                            · by_cases h13 : 6*m + 2 ≤ s + u
                              · by_cases h14 : r + s + 1 ≤ 6*m
                                · refine ⟨0, 1, 1, ?_⟩
                                  unfold FitsShift Fits
                                  omega
                                · by_cases h15 : 9*m + 2 ≤ s + u + v
                                  · refine ⟨1, 2, 0, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                                  · refine ⟨2, 2, -1, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                              · refine ⟨0, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · refine ⟨2, 2, -1, ?_⟩
                            unfold FitsShift Fits
                            omega
                    · by_cases h9 : r + s + u + 1 ≤ 6*m
                      · refine ⟨0, 0, 1, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : 6*m + 3 ≤ s + v
                        · by_cases h11 : 6*m + 2 ≤ u + v
                          · by_cases h12 : r + s + 1 ≤ 6*m
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : 9*m + 2 ≤ s + u + v
                              · refine ⟨1, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 1, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                          · refine ⟨2, 1, 0, ?_⟩
                            unfold FitsShift Fits
                            omega
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                  · by_cases h8 : 9*m + 2 ≤ s + u + v
                    · by_cases h9 : 6*m + 3 ≤ s + v
                      · by_cases h10 : 6*m ≤ s + u
                        · by_cases h11 : r + s + 1 ≤ 6*m
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · by_cases h12 : r + u + 2 ≤ 9*m
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : r + v ≤ 9*m + 1
                              · refine ⟨1, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                        · by_cases h11 : r + s + 1 ≤ 6*m
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · refine ⟨1, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                      · by_cases h10 : r + s + 1 ≤ 6*m
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · refine ⟨1, 2, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                    · refine ⟨0, 1, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · by_cases h7 : r + v ≤ 9*m
                  · refine ⟨1, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + u + 1 ≤ 6*m
                    · refine ⟨0, 0, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
              · by_cases h6 : r + u + 1 ≤ 9*m
                · refine ⟨1, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
                · by_cases h7 : r + s + 1 ≤ 6*m
                  · refine ⟨0, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · refine ⟨2, 2, -1, ?_⟩
                    unfold FitsShift Fits
                    omega
            · by_cases h5 : r + s + 1 ≤ 6*m
              · by_cases h6 : 2 ≤ v
                · by_cases h7 : r + s + u + 1 ≤ 6*m
                  · refine ⟨0, 0, 1, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + v ≤ 6*m
                    · refine ⟨0, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, -1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · refine ⟨0, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
              · refine ⟨2, 1, -1, ?_⟩
                unfold FitsShift Fits
                omega
        · refine ⟨0, 0, 1, ?_⟩
          unfold FitsShift Fits
          omega
      · refine ⟨0, 1, 0, ?_⟩
        unfold FitsShift Fits
        omega
    · by_cases h1 : r + s + u + v ≤ 6*m
      · refine ⟨0, 0, 0, ?_⟩
        unfold FitsShift Fits
        omega
      · refine ⟨2, 1, -1, ?_⟩
        unfold FitsShift Fits
        omega
  · intro m r s u v hm hr hs hu hv hU hV hUV hD hE
    unfold Lex4 Lex3 at *
    by_cases h0 : 2 ≤ s + v
    · by_cases h1 : 1 ≤ s + u
      · by_cases h2 : 2 ≤ u + v
        · by_cases h3 : r + s + u + v ≤ 6*m + 1
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 2 ≤ s + u + v
            · by_cases h5 : 2 ≤ v
              · by_cases h6 : 1 ≤ u
                · by_cases h7 : r + u + v ≤ 12*m + 1
                  · by_cases h8 : r + v ≤ 9*m + 1
                    · by_cases h9 : r + u ≤ 9*m
                      · refine ⟨1, 1, 0, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : r + s + v ≤ 6*m + 1
                        · refine ⟨0, 1, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · by_cases h11 : 6*m + 3 ≤ u + v
                          · by_cases h12 : 6*m + 1 ≤ s + u
                            · by_cases h13 : 6*m + 3 ≤ s + u
                              · by_cases h14 : r + s ≤ 6*m
                                · refine ⟨0, 1, 1, ?_⟩
                                  unfold FitsShift Fits
                                  omega
                                · by_cases h15 : 9*m + 3 ≤ s + u + v
                                  · refine ⟨1, 2, 0, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                                  · refine ⟨2, 2, -1, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                              · refine ⟨0, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · refine ⟨2, 2, -1, ?_⟩
                            unfold FitsShift Fits
                            omega
                    · by_cases h9 : r + s + u ≤ 6*m
                      · refine ⟨0, 0, 1, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : 6*m + 4 ≤ s + v
                        · by_cases h11 : r + s ≤ 6*m
                          · by_cases h12 : 6*m + 3 ≤ u + v
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · refine ⟨2, 1, 0, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · by_cases h12 : 9*m + 3 ≤ s + u + v
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · refine ⟨2, 1, 0, ?_⟩
                              unfold FitsShift Fits
                              omega
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                  · by_cases h8 : 9*m + 3 ≤ s + u + v
                    · by_cases h9 : 6*m + 4 ≤ s + v
                      · by_cases h10 : 6*m + 1 ≤ s + u
                        · by_cases h11 : r + s ≤ 6*m
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · by_cases h12 : r + u + 1 ≤ 9*m
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : r + v ≤ 9*m + 2
                              · refine ⟨1, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                        · by_cases h11 : r + s ≤ 6*m
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · refine ⟨1, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                      · by_cases h10 : r + s ≤ 6*m
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · refine ⟨1, 2, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                    · refine ⟨0, 1, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · by_cases h7 : r + v ≤ 9*m + 1
                  · refine ⟨1, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + u ≤ 6*m
                    · refine ⟨0, 0, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
              · by_cases h6 : r + u ≤ 9*m
                · refine ⟨1, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
                · by_cases h7 : r + s ≤ 6*m
                  · refine ⟨0, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · refine ⟨2, 2, -1, ?_⟩
                    unfold FitsShift Fits
                    omega
            · by_cases h5 : r + s ≤ 6*m
              · by_cases h6 : 2 ≤ v
                · by_cases h7 : r + s + u ≤ 6*m
                  · refine ⟨0, 0, 1, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + v ≤ 6*m + 1
                    · refine ⟨0, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, -1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · refine ⟨0, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
              · refine ⟨2, 1, -1, ?_⟩
                unfold FitsShift Fits
                omega
        · by_cases h3 : 3 ≤ s
          · refine ⟨2, 1, -1, ?_⟩
            unfold FitsShift Fits
            omega
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
      · refine ⟨0, 0, 1, ?_⟩
        unfold FitsShift Fits
        omega
    · by_cases h1 : r + s + u + v ≤ 6*m + 1
      · refine ⟨0, 0, 0, ?_⟩
        unfold FitsShift Fits
        omega
      · refine ⟨0, 1, 0, ?_⟩
        unfold FitsShift Fits
        omega
  · intro m r s u v hm hr hs hu hv hU hV hUV hD hE
    unfold Lex4 Lex3 at *
    by_cases h0 : 2 ≤ u + v
    · by_cases h1 : 2 ≤ s + v
      · by_cases h2 : 1 ≤ s + u
        · by_cases h3 : r + s + u + v ≤ 6*m + 2
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 3 ≤ s + u + v
            · by_cases h5 : 2 ≤ v
              · by_cases h6 : 1 ≤ u
                · by_cases h7 : r + u + v ≤ 12*m + 4
                  · by_cases h8 : r + v ≤ 9*m + 3
                    · by_cases h9 : r + u ≤ 9*m + 2
                      · refine ⟨1, 1, 0, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : r + s + v ≤ 6*m + 2
                        · refine ⟨0, 1, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · by_cases h11 : 6*m + 4 ≤ u + v
                          · by_cases h12 : 6*m + 2 ≤ s + u
                            · by_cases h13 : 6*m + 4 ≤ s + u
                              · by_cases h14 : r + s ≤ 6*m + 1
                                · refine ⟨0, 1, 1, ?_⟩
                                  unfold FitsShift Fits
                                  omega
                                · by_cases h15 : 9*m + 5 ≤ s + u + v
                                  · refine ⟨1, 2, 0, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                                  · refine ⟨2, 2, -1, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                              · refine ⟨0, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · refine ⟨2, 2, -1, ?_⟩
                            unfold FitsShift Fits
                            omega
                    · by_cases h9 : r + s + u ≤ 6*m + 1
                      · refine ⟨0, 0, 1, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : 6*m + 5 ≤ s + v
                        · by_cases h11 : 6*m + 4 ≤ u + v
                          · by_cases h12 : r + s ≤ 6*m + 1
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : 9*m + 5 ≤ s + u + v
                              · refine ⟨1, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 1, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                          · refine ⟨2, 1, 0, ?_⟩
                            unfold FitsShift Fits
                            omega
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                  · by_cases h8 : 9*m + 5 ≤ s + u + v
                    · by_cases h9 : 6*m + 5 ≤ s + v
                      · by_cases h10 : 6*m + 2 ≤ s + u
                        · by_cases h11 : r + s ≤ 6*m + 1
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · by_cases h12 : r + u ≤ 9*m + 1
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : r + v ≤ 9*m + 4
                              · refine ⟨1, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                        · by_cases h11 : r + s ≤ 6*m + 1
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · refine ⟨1, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                      · by_cases h10 : r + s ≤ 6*m + 1
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · refine ⟨1, 2, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                    · refine ⟨0, 1, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · by_cases h7 : r + v ≤ 9*m + 3
                  · refine ⟨1, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + u ≤ 6*m + 1
                    · refine ⟨0, 0, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
              · by_cases h6 : r + u ≤ 9*m + 2
                · refine ⟨1, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
                · by_cases h7 : r + s ≤ 6*m + 1
                  · refine ⟨0, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · refine ⟨2, 2, -1, ?_⟩
                    unfold FitsShift Fits
                    omega
            · by_cases h5 : r + s ≤ 6*m + 1
              · by_cases h6 : 2 ≤ v
                · by_cases h7 : r + s + u ≤ 6*m + 1
                  · refine ⟨0, 0, 1, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + v ≤ 6*m + 2
                    · refine ⟨0, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, -1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · refine ⟨0, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
              · refine ⟨2, 1, -1, ?_⟩
                unfold FitsShift Fits
                omega
        · refine ⟨0, 0, 1, ?_⟩
          unfold FitsShift Fits
          omega
      · refine ⟨0, 1, 0, ?_⟩
        unfold FitsShift Fits
        omega
    · by_cases h1 : r + s + u + v ≤ 6*m + 2
      · refine ⟨0, 0, 0, ?_⟩
        unfold FitsShift Fits
        omega
      · refine ⟨2, 1, -1, ?_⟩
        unfold FitsShift Fits
        omega
  · intro m r s u v hm hr hs hu hv hU hV hUV hD hE
    unfold Lex4 Lex3 at *
    by_cases h0 : 2 ≤ s + v
    · by_cases h1 : 1 ≤ s + u
      · by_cases h2 : 2 ≤ u + v
        · by_cases h3 : r + s + u + v ≤ 6*m + 3
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 3 ≤ s + u + v
            · by_cases h5 : 2 ≤ v
              · by_cases h6 : 1 ≤ u
                · by_cases h7 : r + u + v ≤ 12*m + 5
                  · by_cases h8 : r + v ≤ 9*m + 4
                    · by_cases h9 : r + u ≤ 9*m + 3
                      · refine ⟨1, 1, 0, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : r + s + v ≤ 6*m + 3
                        · refine ⟨0, 1, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · by_cases h11 : 6*m + 5 ≤ u + v
                          · by_cases h12 : 6*m + 3 ≤ s + u
                            · by_cases h13 : 6*m + 5 ≤ s + u
                              · by_cases h14 : r + s ≤ 6*m + 2
                                · refine ⟨0, 1, 1, ?_⟩
                                  unfold FitsShift Fits
                                  omega
                                · by_cases h15 : 9*m + 6 ≤ s + u + v
                                  · refine ⟨1, 2, 0, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                                  · refine ⟨2, 2, -1, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                              · refine ⟨0, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · refine ⟨2, 2, -1, ?_⟩
                            unfold FitsShift Fits
                            omega
                    · by_cases h9 : r + s + u ≤ 6*m + 2
                      · refine ⟨0, 0, 1, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : 6*m + 6 ≤ s + v
                        · by_cases h11 : r + s ≤ 6*m + 2
                          · by_cases h12 : 6*m + 5 ≤ u + v
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · refine ⟨2, 1, 0, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · by_cases h12 : 9*m + 6 ≤ s + u + v
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · refine ⟨2, 1, 0, ?_⟩
                              unfold FitsShift Fits
                              omega
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                  · by_cases h8 : 9*m + 6 ≤ s + u + v
                    · by_cases h9 : 6*m + 6 ≤ s + v
                      · by_cases h10 : 6*m + 3 ≤ s + u
                        · by_cases h11 : r + s ≤ 6*m + 2
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · by_cases h12 : r + u ≤ 9*m + 2
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : r + v ≤ 9*m + 5
                              · refine ⟨1, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                        · by_cases h11 : r + s ≤ 6*m + 2
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · refine ⟨1, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                      · by_cases h10 : r + s ≤ 6*m + 2
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · refine ⟨1, 2, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                    · refine ⟨0, 1, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · by_cases h7 : r + v ≤ 9*m + 4
                  · refine ⟨1, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + u ≤ 6*m + 2
                    · refine ⟨0, 0, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
              · by_cases h6 : r + u ≤ 9*m + 3
                · refine ⟨1, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
                · by_cases h7 : r + s ≤ 6*m + 2
                  · refine ⟨0, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · refine ⟨2, 2, -1, ?_⟩
                    unfold FitsShift Fits
                    omega
            · by_cases h5 : r + s ≤ 6*m + 2
              · by_cases h6 : 2 ≤ v
                · by_cases h7 : r + s + u ≤ 6*m + 2
                  · refine ⟨0, 0, 1, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + v ≤ 6*m + 3
                    · refine ⟨0, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, -1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · refine ⟨0, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
              · refine ⟨2, 1, -1, ?_⟩
                unfold FitsShift Fits
                omega
        · by_cases h3 : r + s + u + v ≤ 6*m + 3
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 3 ≤ s + u + v
            · refine ⟨1, 1, 0, ?_⟩
              unfold FitsShift Fits
              omega
            · refine ⟨2, 1, -1, ?_⟩
              unfold FitsShift Fits
              omega
      · refine ⟨0, 0, 1, ?_⟩
        unfold FitsShift Fits
        omega
    · by_cases h1 : r + s + u + v ≤ 6*m + 3
      · refine ⟨0, 0, 0, ?_⟩
        unfold FitsShift Fits
        omega
      · refine ⟨0, 1, 0, ?_⟩
        unfold FitsShift Fits
        omega
  · intro m r s u v hm hr hs hu hv hU hV hUV hD hE
    unfold Lex4 Lex3 at *
    by_cases h0 : 2 ≤ u + v
    · by_cases h1 : 2 ≤ s + v
      · by_cases h2 : 1 ≤ s + u
        · by_cases h3 : r + s + u + v ≤ 6*m + 4
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 4 ≤ s + u + v
            · by_cases h5 : 2 ≤ v
              · by_cases h6 : 1 ≤ u
                · by_cases h7 : r + u + v ≤ 12*m + 8
                  · by_cases h8 : r + v ≤ 9*m + 6
                    · by_cases h9 : r + u ≤ 9*m + 5
                      · refine ⟨1, 1, 0, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : r + s + v ≤ 6*m + 4
                        · refine ⟨0, 1, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · by_cases h11 : 6*m + 6 ≤ u + v
                          · by_cases h12 : 6*m + 4 ≤ s + u
                            · by_cases h13 : 6*m + 6 ≤ s + u
                              · by_cases h14 : r + s ≤ 6*m + 3
                                · refine ⟨0, 1, 1, ?_⟩
                                  unfold FitsShift Fits
                                  omega
                                · by_cases h15 : 9*m + 8 ≤ s + u + v
                                  · refine ⟨1, 2, 0, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                                  · refine ⟨2, 2, -1, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                              · refine ⟨0, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · refine ⟨2, 2, -1, ?_⟩
                            unfold FitsShift Fits
                            omega
                    · by_cases h9 : r + s + u ≤ 6*m + 3
                      · refine ⟨0, 0, 1, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : 6*m + 7 ≤ s + v
                        · by_cases h11 : 6*m + 6 ≤ u + v
                          · by_cases h12 : r + s ≤ 6*m + 3
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : 9*m + 8 ≤ s + u + v
                              · refine ⟨1, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 1, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                          · refine ⟨2, 1, 0, ?_⟩
                            unfold FitsShift Fits
                            omega
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                  · by_cases h8 : 9*m + 8 ≤ s + u + v
                    · by_cases h9 : 6*m + 7 ≤ s + v
                      · by_cases h10 : 6*m + 4 ≤ s + u
                        · by_cases h11 : r + s ≤ 6*m + 3
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · by_cases h12 : r + u ≤ 9*m + 4
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : r + v ≤ 9*m + 7
                              · refine ⟨1, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                        · by_cases h11 : r + s ≤ 6*m + 3
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · refine ⟨1, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                      · by_cases h10 : r + s ≤ 6*m + 3
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · refine ⟨1, 2, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                    · refine ⟨0, 1, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · by_cases h7 : r + v ≤ 9*m + 6
                  · refine ⟨1, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + u ≤ 6*m + 3
                    · refine ⟨0, 0, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
              · by_cases h6 : r + u ≤ 9*m + 5
                · refine ⟨1, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
                · by_cases h7 : r + s ≤ 6*m + 3
                  · refine ⟨0, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · refine ⟨2, 2, -1, ?_⟩
                    unfold FitsShift Fits
                    omega
            · by_cases h5 : r + s ≤ 6*m + 3
              · by_cases h6 : 2 ≤ v
                · by_cases h7 : r + s + u ≤ 6*m + 3
                  · refine ⟨0, 0, 1, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + v ≤ 6*m + 4
                    · refine ⟨0, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, -1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · refine ⟨0, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
              · refine ⟨2, 1, -1, ?_⟩
                unfold FitsShift Fits
                omega
        · refine ⟨0, 0, 1, ?_⟩
          unfold FitsShift Fits
          omega
      · refine ⟨0, 1, 0, ?_⟩
        unfold FitsShift Fits
        omega
    · by_cases h1 : r + s + u + v ≤ 6*m + 4
      · refine ⟨0, 0, 0, ?_⟩
        unfold FitsShift Fits
        omega
      · refine ⟨2, 1, -1, ?_⟩
        unfold FitsShift Fits
        omega
  · intro m r s u v hm hr hs hu hv hU hV hUV hD hE
    unfold Lex4 Lex3 at *
    by_cases h0 : 2 ≤ s + v
    · by_cases h1 : 1 ≤ s + u
      · by_cases h2 : 2 ≤ u + v
        · by_cases h3 : r + s + u + v ≤ 6*m + 5
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
          · by_cases h4 : 3*m + 4 ≤ s + u + v
            · by_cases h5 : 2 ≤ v
              · by_cases h6 : 1 ≤ u
                · by_cases h7 : r + u + v ≤ 12*m + 9
                  · by_cases h8 : r + v ≤ 9*m + 7
                    · by_cases h9 : r + u ≤ 9*m + 6
                      · refine ⟨1, 1, 0, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : r + s + v ≤ 6*m + 5
                        · refine ⟨0, 1, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · by_cases h11 : 6*m + 7 ≤ u + v
                          · by_cases h12 : 6*m + 5 ≤ s + u
                            · by_cases h13 : 6*m + 7 ≤ s + u
                              · by_cases h14 : r + s ≤ 6*m + 4
                                · refine ⟨0, 1, 1, ?_⟩
                                  unfold FitsShift Fits
                                  omega
                                · by_cases h15 : 9*m + 9 ≤ s + u + v
                                  · refine ⟨1, 2, 0, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                                  · refine ⟨2, 2, -1, ?_⟩
                                    unfold FitsShift Fits
                                    omega
                              · refine ⟨0, 1, 1, ?_⟩
                                unfold FitsShift Fits
                                omega
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · refine ⟨2, 2, -1, ?_⟩
                            unfold FitsShift Fits
                            omega
                    · by_cases h9 : r + s + u ≤ 6*m + 4
                      · refine ⟨0, 0, 1, ?_⟩
                        unfold FitsShift Fits
                        omega
                      · by_cases h10 : 6*m + 8 ≤ s + v
                        · by_cases h11 : r + s ≤ 6*m + 4
                          · by_cases h12 : 6*m + 7 ≤ u + v
                            · refine ⟨0, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · refine ⟨2, 1, 0, ?_⟩
                              unfold FitsShift Fits
                              omega
                          · by_cases h12 : 9*m + 9 ≤ s + u + v
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · refine ⟨2, 1, 0, ?_⟩
                              unfold FitsShift Fits
                              omega
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                  · by_cases h8 : 9*m + 9 ≤ s + u + v
                    · by_cases h9 : 6*m + 8 ≤ s + v
                      · by_cases h10 : 6*m + 5 ≤ s + u
                        · by_cases h11 : r + s ≤ 6*m + 4
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · by_cases h12 : r + u ≤ 9*m + 5
                            · refine ⟨1, 1, 1, ?_⟩
                              unfold FitsShift Fits
                              omega
                            · by_cases h13 : r + v ≤ 9*m + 8
                              · refine ⟨1, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                              · refine ⟨2, 2, 0, ?_⟩
                                unfold FitsShift Fits
                                omega
                        · by_cases h11 : r + s ≤ 6*m + 4
                          · refine ⟨0, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                          · refine ⟨1, 1, 1, ?_⟩
                            unfold FitsShift Fits
                            omega
                      · by_cases h10 : r + s ≤ 6*m + 4
                        · refine ⟨0, 1, 1, ?_⟩
                          unfold FitsShift Fits
                          omega
                        · refine ⟨1, 2, 0, ?_⟩
                          unfold FitsShift Fits
                          omega
                    · refine ⟨0, 1, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · by_cases h7 : r + v ≤ 9*m + 7
                  · refine ⟨1, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + u ≤ 6*m + 4
                    · refine ⟨0, 0, 1, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
              · by_cases h6 : r + u ≤ 9*m + 6
                · refine ⟨1, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
                · by_cases h7 : r + s ≤ 6*m + 4
                  · refine ⟨0, 1, 0, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · refine ⟨2, 2, -1, ?_⟩
                    unfold FitsShift Fits
                    omega
            · by_cases h5 : r + s ≤ 6*m + 4
              · by_cases h6 : 2 ≤ v
                · by_cases h7 : r + s + u ≤ 6*m + 4
                  · refine ⟨0, 0, 1, ?_⟩
                    unfold FitsShift Fits
                    omega
                  · by_cases h8 : r + s + v ≤ 6*m + 5
                    · refine ⟨0, 1, 0, ?_⟩
                      unfold FitsShift Fits
                      omega
                    · refine ⟨2, 1, -1, ?_⟩
                      unfold FitsShift Fits
                      omega
                · refine ⟨0, 1, 0, ?_⟩
                  unfold FitsShift Fits
                  omega
              · refine ⟨2, 1, -1, ?_⟩
                unfold FitsShift Fits
                omega
        · by_cases h3 : 3 ≤ s
          · by_cases h4 : r + u + v ≤ 6*m + 2
            · refine ⟨2, 1, -1, ?_⟩
              unfold FitsShift Fits
              omega
            · refine ⟨1, 1, 0, ?_⟩
              unfold FitsShift Fits
              omega
          · refine ⟨0, 0, 0, ?_⟩
            unfold FitsShift Fits
            omega
      · refine ⟨0, 0, 1, ?_⟩
        unfold FitsShift Fits
        omega
    · by_cases h1 : r + s + u + v ≤ 6*m + 5
      · refine ⟨0, 0, 0, ?_⟩
        unfold FitsShift Fits
        omega
      · refine ⟨0, 1, 0, ?_⟩
        unfold FitsShift Fits
        omega

private lemma cover0 : ∀ (m r s u v : ℤ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ 6*m+0) (hV : v ≤ 6*m+0) (hUV : u = 6*m+0 → v = 0)
    (hD : Lex3 s u v (3*m+1-1) (6*m+0-(3*m+1)+1) (3*m+0+1)) (hE : Lex4 r s u v (4*m) (m) (m) (m+1)) ,
      ∃ a b c : ℤ, FitsShift (6*m+0) (3*m+1) (3*m+0) r s u v a b c := carry_coverage.residue0

private lemma cover1 : ∀ (m r s u v : ℤ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ 6*m+1) (hV : v ≤ 6*m+1) (hUV : u = 6*m+1 → v = 0)
    (hD : Lex3 s u v (3*m+2-1) (6*m+1-(3*m+2)+1) (3*m+0+1)) (hE : Lex4 r s u v (4*m) (m+1) (m) (5*m+2)) ,
      ∃ a b c : ℤ, FitsShift (6*m+1) (3*m+2) (3*m+0) r s u v a b c := carry_coverage.residue1

private lemma cover2 : ∀ (m r s u v : ℤ)
    (hm : 0 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ 6*m+2) (hV : v ≤ 6*m+2) (hUV : u = 6*m+2 → v = 0)
    (hD : Lex3 s u v (3*m+2-1) (6*m+2-(3*m+2)+1) (3*m+1+1)) (hE : Lex4 r s u v (4*m+1) (m+1) (m) (m+1)) ,
      ∃ a b c : ℤ, FitsShift (6*m+2) (3*m+2) (3*m+1) r s u v a b c := carry_coverage.residue2

private lemma cover3 : ∀ (m r s u v : ℤ)
    (hm : 0 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ 6*m+3) (hV : v ≤ 6*m+3) (hUV : u = 6*m+3 → v = 0)
    (hD : Lex3 s u v (3*m+3-1) (6*m+3-(3*m+3)+1) (3*m+1+1)) (hE : Lex4 r s u v (4*m+2) (m) (m+1) (5*m+3)) ,
      ∃ a b c : ℤ, FitsShift (6*m+3) (3*m+3) (3*m+1) r s u v a b c := carry_coverage.residue3

private lemma cover4 : ∀ (m r s u v : ℤ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ 6*m+4) (hV : v ≤ 6*m+4) (hUV : u = 6*m+4 → v = 0)
    (hD : Lex3 s u v (3*m+3-1) (6*m+4-(3*m+3)+1) (3*m+2+1)) (hE : Lex4 r s u v (4*m+3) (m) (m+1) (m+2)) ,
      ∃ a b c : ℤ, FitsShift (6*m+4) (3*m+3) (3*m+2) r s u v a b c := carry_coverage.residue4

private lemma cover5 : ∀ (m r s u v : ℤ)
    (hm : 0 ≤ m) (hr : 1 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : u ≤ 6*m+5) (hV : v ≤ 6*m+5) (hUV : u = 6*m+5 → v = 0)
    (hD : Lex3 s u v (3*m+4-1) (6*m+5-(3*m+4)+1) (3*m+2+1)) (hE : Lex4 r s u v (4*m+3) (m+1) (m+1) (5*m+5)) ,
      ∃ a b c : ℤ, FitsShift (6*m+5) (3*m+4) (3*m+2) r s u v a b c := carry_coverage.residue5

private lemma weights {n h j : ℤ} (hn : 1 ≤ n) (hj : 2*j ≤ n ∧ n ≤ 2*j+1)
    (hh : h = n-j+1) : 1 ≤ B n ∧ B n < C n ∧ C n < D n h j ∧ n*C n < 2*D n h j := by
  have hB := B_pos (show 0 ≤ n by omega)
  have hC := C_pos (show 0 ≤ n by omega)
  have hC' : B n < C n := by
    unfold C
    have hm := mul_le_mul_of_nonneg_right hn hB.le
    simpa only [one_mul] using (show 1 * B n < n * B n + 1 by omega)
  rw [D_digits, hh, digits3]
  have hp := mul_nonneg (show 0 ≤ n-(n-j+1)+1 by omega) hB.le
  have hm := mul_le_mul_of_nonneg_right (show 1 ≤ n-j+1-1 by omega) hC.le
  have hm' := mul_le_mul_of_nonneg_right (show n ≤ 2*(n-j+1-1) by omega) hC.le
  rw [mul_assoc] at hm'
  simp only [one_mul] at hm
  have hu : 1 ≤ B n := by unfold B; omega
  exact ⟨hu,hC',by omega,by omega⟩

private lemma before_C {n k : ℤ} (hn : 1 ≤ n) (hl : B n ≤ k) (hu : k < C n) :
    ∃ a b : ℤ, Fits n 1 a b 0 0 ∧ a + b * B n = k := by
  let u := k / B n
  let v := k % B n
  have hB := B_pos (show 0 ≤ n by omega)
  have hv0 : 0 ≤ v := Int.emod_nonneg _ hB.ne'
  have hvB : v < B n := Int.emod_lt_of_pos _ hB
  have hvn : v ≤ n := by unfold B at hvB; omega
  have he : u * B n + v = k := by
    simpa only [u,v,mul_comm] using Int.mul_ediv_add_emod k (B n)
  have hu1 : 1 ≤ u := (Int.le_ediv_iff_mul_le hB).2 (by simpa using hl)
  have hun : u ≤ n := by
    by_contra! gt
    have hm := mul_le_mul_of_nonneg_right (show n+1 ≤ u by omega) hB.le
    rw [add_mul,one_mul] at hm
    unfold C at hu
    omega
  by_cases h : u + v ≤ n
  · exact ⟨v,u,by unfold Fits; omega,by omega⟩
  · have hun' : u < n := by
      by_contra! heq
      have eq : u = n := by omega
      rw [eq] at he
      unfold C at hu
      omega
    have hv2 : 2 ≤ v := by omega
    refine ⟨v-B n,u+1,?_,?_⟩
    · unfold Fits B
      omega
    · rw [add_mul,one_mul]
      omega

private lemma before_D {n h j k : ℤ} (hn : 1 ≤ n) (hj : 2*j ≤ n ∧ n ≤ 2*j+1)
    (hh : h = n-j+1) (hl : C n ≤ k) (hu : k < D n h j) :
    ∃ a b c : ℤ, Fits n 1 a b c 0 ∧ a + b * B n + c * C n = k := by
  have hC := C_pos (show 0 ≤ n by omega)
  obtain ⟨s,u,v,hs,hcan,eqk⟩ := divmod3 (show 0 ≤ n by omega) (hC.le.trans hl)
  obtain ⟨hU0,hV0,hU,hV,hUV⟩ := hcan
  have hs1 : 1 ≤ s := by
    by_contra! hb
    have hz : s = 0 := by omega
    rw [eqk, hz, digits3, zero_mul, zero_add] at hl
    have := (tail_bounds (show Canonical n u v from ⟨hU0,hV0,hU,hV,hUV⟩)).2
    omega
  have hcanD : Canonical n j (j+1) := by
    unfold Canonical
    omega
  have hlex : Lex3 s u v (n-j) j (j+1) := by
    rw [eqk, D_digits, hh] at hu
    obtain hp : n-j+1-1=n-j := by omega
    obtain hq : n-(n-j+1)+1=j := by omega
    rw [hp,hq] at hu
    exact (lex3_iff (show Canonical n u v from ⟨hU0,hV0,hU,hV,hUV⟩) hcanD).mpr hu
  unfold Lex3 at hlex
  have cases : Fits n 1 v u s 0 ∨ Fits n 1 (v-B n) (u+1) s 0 ∨
      Fits n 1 (v-1) (u-n) (s+1) 0 ∨ Fits n 1 (v-1-B n) (u-n+1) (s+1) 0 := by
    unfold Fits B
    omega
  rcases cases with h | h | h | h
  · exact ⟨v,u,s,h,by rw [eqk,digits3]; ring⟩
  · exact ⟨v-B n,u+1,s,h,by rw [eqk,digits3]; ring⟩
  · exact ⟨v-1,u-n,s+1,h,by rw [eqk,digits3,C]; ring⟩
  · exact ⟨v-1-B n,u-n+1,s+1,h,by rw [eqk,digits3,C]; ring⟩

private lemma no_relation_D {n h j q a b c : ℤ}
    (hn : 1 ≤ n) (hj : 2*j ≤ n ∧ n ≤ 2*j+1) (hh : h = n-j+1)
    (hq : 0 < q) (hf : Fits n q a b c 0)
    (he : a + b * B n + c * C n = q * D n h j) : False := by
  obtain ⟨hB,hBC,hCD,h2D⟩ := weights hn hj hh
  have bound := (weighted_bound hq.le hf
    (x := 1) (y := B n) (z := C n) (w := 0) (M := C n)
    zero_le_one (by omega) (by omega) (by omega)
    (by omega) (by omega) le_rfl (by omega)).2
  simp only [mul_one,mul_zero,add_zero] at bound
  have q1 : q = 1 := by
    by_contra hq1
    have hb := mul_le_mul_of_nonneg_right (show 2 ≤ q by omega) (show 0 ≤ D n h j by omega)
    omega
  subst q
  rw [one_mul] at he
  have hcan : Canonical n j (j+1) := by unfold Canonical; omega
  have hb := tail_bounds hcan
  have hD : D n h j = (n-j)*C n + j*B n + (j+1) := by
    rw [D_digits,digits3,hh]
    ring
  rw [hD] at he
  have ab := weighted_bound (n := n) (q := 1) (a := a) (b := b) (c := c) (d := 0)
    (x := 1) (y := B n) (z := 0) (w := 0) (M := B n) (by omega)
    (by unfold Fits at hf ⊢; exact hf)
    zero_le_one (by omega) le_rfl le_rfl hB le_rfl (by omega) (by omega)
  simp only [mul_one,mul_zero,add_zero] at ab
  have nc : n*B n < C n := by unfold C; omega
  have hlo : n-j ≤ c := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show c+1 ≤ n-j by omega) (show 0 ≤ C n by omega)
    rw [add_mul,one_mul] at hh
    omega
  have hhi : c ≤ n-j+1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show n-j+2 ≤ c by omega) (show 0 ≤ C n by omega)
    rw [add_mul] at hh
    omega
  let A := c-(n-j)
  let T := b-j+A*n
  have aeq : a = j+1-A-T*B n := by
    have ha : c = n-j+A := by dsimp [A]; omega
    have ht : b = j-A*n+T := by dsimp [T]; omega
    rw [ha,ht,C] at he
    linear_combination he
  have hA0 : 0 ≤ A := by dsimp [A]; omega
  have hA1 : A ≤ 1 := by dsimp [A]; omega
  obtain ⟨ha,ha',_⟩ := fits_bounds (by omega : 0 ≤ (1:ℤ)) hf
  have ht0 : -1 ≤ T := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show T ≤ -2 by omega) (show 0 ≤ B n by omega)
    unfold B at hh aeq
    omega
  have ht1 : T ≤ 1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ T by omega) (show 0 ≤ B n by omega)
    unfold B at hh aeq
    omega
  have beq : b = j-A*n+T := by dsimp [T]; omega
  have ceq : c = n-j+A := by dsimp [A]; omega
  clear_value A T
  rw [aeq,beq,ceq] at hf
  unfold Fits B at hf
  interval_cases A <;> interval_cases T <;> omega

private lemma shifts_of_relation {n h j r s u v a b c d : ℤ}
    (hn : 1 ≤ n) (hj : 2*j ≤ n ∧ n ≤ 2*j+1) (hh : h = n-j+1)
    (hcan : Canonical n u v) (ht : 0 ≤ digits3 n s u v)
    (htD : digits3 n s u v < D n h j) (hf : Fits n 1 a b c d)
    (he : a+b*B n+c*C n+d*D n h j = digits4 n h j r s u v) :
    ∃ A T W : ℤ, -1 ≤ A ∧ A ≤ 2 ∧ -3 ≤ T ∧ T ≤ 3 ∧ -3 ≤ W ∧ W ≤ 3 ∧
      FitsShift n h j r s u v A T W := by
  obtain ⟨hB,hBC,hCD,h2D⟩ := weights hn hj hh
  let A := d-r
  let T := c-s+A*h
  let W := b-u-A*(h-1)+T*n
  have de : d = r+A := by dsimp [A]; omega
  have ce : c = s-A*h+T := by dsimp [T]; omega
  have be : b = u+A*(h-1)-T*n+W := by dsimp [W]; omega
  have Dnon : 0 ≤ D n h j := by omega
  have Cnon : 0 ≤ C n := by omega
  have Bnon : 0 ≤ B n := by omega
  have small := weighted_bound (n := n) (q := 1) (a := a) (b := b) (c := c) (d := d)
    (x := 1) (y := B n) (z := C n) (w := 0) (M := C n) (by omega) hf
    zero_le_one Bnon Cnon le_rfl (by omega) hBC.le le_rfl Cnon
  simp only [mul_one,mul_zero,add_zero] at small
  have relA : a+b*B n+c*C n = digits3 n s u v - A*D n h j := by
    rw [de, digits4] at he
    rw [add_mul] at he
    omega
  have Alo : -1 ≤ A := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_right (show A ≤ -2 by omega) Dnon
    omega
  have Ahi : A ≤ 2 := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_right (show 3 ≤ A by omega) Dnon
    omega
  obtain ⟨u0,v0,uN,vN,hUV⟩ := hcan
  have innerU : -n ≤ u+A*(h-1) ∧ u+A*(h-1) ≤ 2*n+1 := by
    clear_value A
    interval_cases A <;> omega
  have innerV : -n ≤ v-A*j ∧ v-A*j ≤ 2*n := by
    clear_value A
    interval_cases A <;> omega
  have innerMul : -(n)*B n ≤ (u+A*(h-1))*B n ∧ (u+A*(h-1))*B n ≤ (2*n+1)*B n := ⟨mul_le_mul_of_nonneg_right innerU.1 Bnon,
    mul_le_mul_of_nonneg_right innerU.2 Bnon⟩
  let Z := (u+A*(h-1))*B n+(v-A*j)
  have ZB : -2*C n < Z ∧ Z < 3*C n := by
    have h1 : -(n*B n)-n > -2*C n := by
      have hm := mul_le_mul_of_nonneg_left hB (show 0 ≤ n by omega)
      rw [mul_one] at hm
      unfold C
      omega
    have h2 : (2*n+1)*B n+2*n < 3*C n := by
      unfold C B
      nlinarith [sq_nonneg (n-1)]
    obtain ⟨lo,hi⟩ := innerMul
    rw [neg_mul] at lo
    dsimp only [Z]
    omega
  have ab := weighted_bound (n := n) (q := 1) (a := a) (b := b) (c := c) (d := d)
    (x := 1) (y := B n) (z := 0) (w := 0) (M := B n) (by omega) hf
    zero_le_one Bnon le_rfl le_rfl hB le_rfl Bnon Bnon
  simp only [mul_one,mul_zero,add_zero] at ab
  have nBC : n*B n < C n := by unfold C; omega
  have relT : a+b*B n = Z-T*C n := by
    unfold Z
    rw [ce, D, digits3] at relA
    linear_combination relA
  have Tlo : -3 ≤ T := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show T ≤ -4 by omega) Cnon
    omega
  have Thi : T ≤ 3 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show 4 ≤ T by omega) Cnon
    omega
  have ae : a = v-A*j-T-W*B n := by
    rw [be, C] at relT
    unfold Z at relT
    linear_combination relT
  obtain ⟨alo,ahi,_⟩ := fits_bounds (by omega : 0 ≤ (1:ℤ)) hf
  have Wlo : -3 ≤ W := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show W ≤ -4 by omega) Bnon
    unfold B at hh ae
    omega
  have Whi : W ≤ 3 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show 4 ≤ W by omega) Bnon
    unfold B at hh ae
    omega
  exact ⟨A,T,W,Alo,Ahi,Tlo,Thi,Wlo,Whi,by unfold B at ae; unfold FitsShift; rwa [← ae, ← be, ← ce, ← de]⟩

private lemma no_relation_E {n h j r s u v q a b c d : ℤ}
    (hn : 1 ≤ n) (hj : 2*j ≤ n ∧ n ≤ 2*j+1) (hh : h = n-j+1)
    (hcan : Canonical n u v) (ht : 0 < digits3 n s u v) (htD : digits3 n s u v < D n h j)
    (hr : n ≤ 2*r) (hq : 0 < q) (hf : Fits n q a b c d)
    (he : a+b*B n+c*C n+d*D n h j = q*digits4 n h j r s u v)
    (noShift : ∀ A T W : ℤ, -1 ≤ A → A ≤ 2 → -3 ≤ T → T ≤ 3 → -3 ≤ W → W ≤ 3 →
      ¬ FitsShift n h j r s u v A T W) : False := by
  obtain ⟨hB,hBC,hCD,_⟩ := weights hn hj hh
  have hD : 0 ≤ D n h j := by omega
  have hE : n * D n h j < 2 * digits4 n h j r s u v := by
    have hm := mul_le_mul_of_nonneg_right hr hD
    unfold digits4
    rw [mul_add, ← mul_assoc]
    omega
  have bound := (weighted_bound hq.le hf
    (x := 1) (y := B n) (z := C n) (w := D n h j) (M := D n h j)
    zero_le_one (by omega) (by omega) hD (by omega) (by omega) hCD.le le_rfl).2
  simp only [mul_one] at bound
  have q1 : q = 1 := by
    by_contra hq1
    have en : 0 ≤ digits4 n h j r s u v := by
      have := mul_nonneg (show 0 ≤ n by omega) hD
      omega
    have hm := mul_le_mul_of_nonneg_right (show 2 ≤ q by omega) en
    omega
  subst q
  rw [one_mul] at he
  obtain ⟨A,T,W,hAl,hAh,hTl,hTh,hWl,hWh,hfits⟩ :=
    shifts_of_relation hn hj hh hcan ht.le htD hf he
  exact noShift A T W hAl hAh hTl hTh hWl hWh hfits

private structure EndCertificate (n h j E : ℤ) : Prop where
  greater : D n h j < E
  valid : ∀ q a b c d : ℤ, 0 < q → Fits n q a b c d →
    a+b*B n+c*C n+d*D n h j ≠ q*E
  earlier : ∀ k : ℤ, D n h j ≤ k → k < E →
    ∃ a b c d : ℤ, Fits n 1 a b c d ∧ a+b*B n+c*C n+d*D n h j = k

private lemma fit_shift_value (n h j r s u v A T W : ℤ) :
    (v-A*j-T-W*(n+1)) + (u+A*(h-1)-T*n+W)*B n + (s-A*h+T)*C n +
      (r+A)*D n h j = digits4 n h j r s u v := by
  unfold digits4 digits3 D C B
  ring

private lemma radix_certificate {n h j R S U V : ℤ}
    (hn : 1 ≤ n) (hj : 2*j ≤ n ∧ n ≤ 2*j+1) (hh : h = n-j+1)
    (hR : 1 ≤ R) (hR2 : n ≤ 2*R) (hS : 0 ≤ S)
    (hCan : Canonical n U V) (hVpos : 0 < V)
    (hT : Lex3 S U V (h-1) (n-h+1) (j+1))
    (hcover : ∀ r s u v : ℤ, 1 ≤ r → 0 ≤ s → Canonical n u v →
      Lex3 s u v (h-1) (n-h+1) (j+1) → Lex4 r s u v R S U V →
      ∃ A T W : ℤ, FitsShift n h j r s u v A T W)
    (noShift : ∀ A T W : ℤ, -1 ≤ A → A ≤ 2 → -3 ≤ T → T ≤ 3 → -3 ≤ W → W ≤ 3 →
      ¬ FitsShift n h j R S U V A T W) :
    EndCertificate n h j (digits4 n h j R S U V) := by
  have hCanD : Canonical n (n-h+1) (j+1) := by unfold Canonical; omega
  have hTD := (lex3_iff hCan hCanD).mp hT
  rw [← D_digits] at hTD
  obtain ⟨hB,hBC,hCD,_⟩ := weights hn hj hh
  have hD : 0 < D n h j := by omega
  have hTpos : 0 < digits3 n S U V := by
    have := mul_nonneg hS (show 0 ≤ C n by omega)
    have := mul_nonneg hCan.1 (show 0 ≤ B n by omega)
    unfold digits3
    omega
  constructor
  · have hm := mul_le_mul_of_nonneg_right hR hD.le
    simp only [one_mul] at hm
    unfold digits4
    omega
  · intro q a b c d hq hf he
    exact no_relation_E hn hj hh hCan hTpos hTD hR2 hq hf he noShift
  · intro k hk hkE
    obtain ⟨r,s,u,v,hr,hs,hcan,ht,htD,he⟩ := divmod4 (show 0 ≤ n by omega) hD hk
    have hlexD : Lex3 s u v (h-1) (n-h+1) (j+1) :=
      (lex3_iff hcan hCanD).mpr (by rwa [← D_digits])
    have hlexE : Lex4 r s u v R S U V := lex4_of_lt hD hcan hCan ht htD hTpos.le hTD (he ▸ hkE)
    obtain ⟨A,T,W,hFit⟩ := hcover r s u v hr hs hcan hlexD hlexE
    exact ⟨_,_,_,_,hFit,(fit_shift_value n h j r s u v A T W).trans he.symm⟩

/-- The digit positions at the proposed first admissible value are affine in the quotient by six. -/
private structure ResidueRow where
  n : ℤ
  h : ℤ
  j : ℤ
  r : ℤ
  s : ℤ
  u : ℤ
  v : ℤ
  vSlope : ℤ

private def shiftScore (row : ResidueRow) (m A T W : ℤ) (neg : Bool) (mask : Fin 16) : ℤ :=
  let n := 6*m+row.n
  let h := 3*m+row.h
  let j := 3*m+row.j
  let r := 4*m+row.r
  let s := m+row.s
  let u := m+row.u
  let v := row.vSlope*m+row.v
  let vec : Fin 4 → ℤ := ![v-A*j-T-W*(n+1),u+A*(h-1)-T*n+W,s-A*h+T,r+A]
  (∑ i : Fin 4, if mask.val.testBit i.val then (if neg then -vec i else vec i) else 0) +
    if neg then 1 else 0

private lemma score_le {row : ResidueRow} {m A T W : ℤ} {neg : Bool} {mask : Fin 16}
    (hFit : FitsShift (6*m+row.n) (3*m+row.h) (3*m+row.j)
      (4*m+row.r) (m+row.s) (m+row.u) (row.vSlope*m+row.v) A T W) :
    shiftScore row m A T W neg mask ≤ 6*m+row.n := by
  let n := 6*m+row.n
  let h := 3*m+row.h
  let j := 3*m+row.j
  let r := 4*m+row.r
  let s := m+row.s
  let u := m+row.u
  let v := row.vSlope*m+row.v
  let a := v-A*j-T-W*(n+1)
  let b := u+A*(h-1)-T*n+W
  let c := s-A*h+T
  let d := r+A
  let vec : Fin 4 → ℤ := ![a,b,c,d]
  let signed (i : Fin 4) := if neg then -vec i else vec i
  change Fits n 1 a b c d at hFit
  obtain ⟨hpos,hneg⟩ := hFit
  have sum_vec (g : ℤ → ℤ) : (∑ i : Fin 4, g (vec i)) = g a + g b + g c + g d := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change g a + (g b + (g c + (g d + 0))) = _
    ring
  have hb : (∑ i : Fin 4, max (signed i) 0) + (if neg then 1 else 0) ≤ n := by
    cases neg
    · change (∑ i : Fin 4, (fun y : ℤ => max y 0) (vec i)) + 0 ≤ n
      rw [sum_vec (fun y : ℤ => max y 0), add_zero]
      exact hpos
    · change (∑ i : Fin 4, (fun y : ℤ => max (-y) 0) (vec i)) + 1 ≤ n
      rw [sum_vec (fun y : ℤ => max (-y) 0)]
      exact hneg
  change (∑ i : Fin 4, if mask.val.testBit i.val then signed i else 0) +
    (if neg then 1 else 0) ≤ n
  apply le_trans _ hb
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma score_affine (row : ResidueRow) (m m₀ A T W : ℤ) (neg : Bool) (mask : Fin 16) :
    shiftScore row m A T W neg mask = shiftScore row m₀ A T W neg mask +
      (m-m₀)*(shiftScore row (m₀+1) A T W neg mask - shiftScore row m₀ A T W neg mask) := by
  unfold shiftScore
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  split_ifs <;> ring

private def DriftOK (row : ResidueRow) (m₀ : ℤ) : Prop :=
  ∀ (A : Fin 4) (T W : Fin 7), ∃ (neg : Bool) (mask : Fin 16),
    let score (m : ℤ) := shiftScore row m ((A.val : ℤ)-1) ((T.val : ℤ)-3) ((W.val : ℤ)-3) neg mask
    6*m₀+row.n < score m₀ ∧ score m₀+6 ≤ score (m₀+1)

private instance (row : ResidueRow) (m₀ : ℤ) : Decidable (DriftOK row m₀) := by
  unfold DriftOK
  infer_instance

private lemma noShift_by_drift {row : ResidueRow} {m m₀ A T W : ℤ} (hm : m₀ ≤ m)
    (valid : DriftOK row m₀) (hAl : -1 ≤ A) (hAh : A ≤ 2)
    (hTl : -3 ≤ T) (hTh : T ≤ 3) (hWl : -3 ≤ W) (hWh : W ≤ 3) :
    ¬ FitsShift (6*m+row.n) (3*m+row.h) (3*m+row.j)
      (4*m+row.r) (m+row.s) (m+row.u) (row.vSlope*m+row.v) A T W := by
  intro hFit
  let a : Fin 4 := ⟨(A+1).toNat,by omega⟩
  let t : Fin 7 := ⟨(T+3).toNat,by omega⟩
  let w : Fin 7 := ⟨(W+3).toNat,by omega⟩
  have ha : (a.val : ℤ)-1=A := by dsimp [a]; omega
  have ht : (t.val : ℤ)-3=T := by dsimp [t]; omega
  have hw : (w.val : ℤ)-3=W := by dsimp [w]; omega
  obtain ⟨neg,mask,hc⟩ := valid a t w
  dsimp only at hc
  rw [ha,ht,hw] at hc
  have bound := score_le (neg := neg) (mask := mask) hFit
  have hd := mul_le_mul_of_nonneg_left
    (show 6 ≤ shiftScore row (m₀+1) A T W neg mask - shiftScore row m₀ A T W neg mask by omega)
    (show 0 ≤ m-m₀ by omega)
  rw [score_affine row m m₀ A T W neg mask] at bound
  rw [sub_mul] at hd
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma drift0 : DriftOK ⟨0, 1, 0, 0, 0, 0, 1, 1⟩ 1 := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma drift1 : DriftOK ⟨1, 2, 0, 0, 1, 0, 2, 5⟩ 1 := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma drift2 : DriftOK ⟨2, 2, 1, 1, 1, 0, 1, 1⟩ 0 := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma drift3 : DriftOK ⟨3, 3, 1, 2, 0, 1, 3, 5⟩ 0 := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma drift4 : DriftOK ⟨4, 3, 2, 3, 0, 1, 2, 1⟩ 1 := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma drift5 : DriftOK ⟨5, 4, 2, 3, 1, 1, 5, 5⟩ 0 := by
  decide


set_option maxHeartbeats 3000000 in
private lemma end_certificate_0 (m : ℤ) (hm : 1 ≤ m) :
    EndCertificate (6*m+0) (3*m+1) (3*m+0) (digits4 (6*m+0) (3*m+1) (3*m+0) (4*m) (m) (m) (m+1)) := by
  apply radix_certificate <;> try omega
  · unfold Canonical
    omega
  · unfold Lex3
    omega
  · intro r s u v hr hs hc hD hE
    exact carry_coverage.residue0 m r s u v hm hr hs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hD hE
  · intro A T W hAl hAh hTl hTh hWl hWh hfit
    have hh := noShift_by_drift hm drift0 hAl hAh hTl hTh hWl hWh
    exact (by simpa only [one_mul,add_zero] using hh : ¬ FitsShift (6*m+0) (3*m+1) (3*m+0) (4*m) (m) (m) (m+1) A T W) hfit

set_option maxHeartbeats 3000000 in
private lemma end_certificate_1 (m : ℤ) (hm : 1 ≤ m) :
    EndCertificate (6*m+1) (3*m+2) (3*m+0) (digits4 (6*m+1) (3*m+2) (3*m+0) (4*m) (m+1) (m) (5*m+2)) := by
  apply radix_certificate <;> try omega
  · unfold Canonical
    omega
  · unfold Lex3
    omega
  · intro r s u v hr hs hc hD hE
    exact carry_coverage.residue1 m r s u v hm hr hs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hD hE
  · intro A T W hAl hAh hTl hTh hWl hWh hfit
    have hh := noShift_by_drift hm drift1 hAl hAh hTl hTh hWl hWh
    exact (by simpa only [one_mul,add_zero] using hh : ¬ FitsShift (6*m+1) (3*m+2) (3*m+0) (4*m) (m+1) (m) (5*m+2) A T W) hfit

set_option maxHeartbeats 3000000 in
private lemma end_certificate_2 (m : ℤ) (hm : 0 ≤ m) :
    EndCertificate (6*m+2) (3*m+2) (3*m+1) (digits4 (6*m+2) (3*m+2) (3*m+1) (4*m+1) (m+1) (m) (m+1)) := by
  apply radix_certificate <;> try omega
  · unfold Canonical
    omega
  · unfold Lex3
    omega
  · intro r s u v hr hs hc hD hE
    exact carry_coverage.residue2 m r s u v hm hr hs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hD hE
  · intro A T W hAl hAh hTl hTh hWl hWh hfit
    have hh := noShift_by_drift hm drift2 hAl hAh hTl hTh hWl hWh
    exact (by simpa only [one_mul,add_zero] using hh : ¬ FitsShift (6*m+2) (3*m+2) (3*m+1) (4*m+1) (m+1) (m) (m+1) A T W) hfit

set_option maxHeartbeats 3000000 in
private lemma end_certificate_3 (m : ℤ) (hm : 0 ≤ m) :
    EndCertificate (6*m+3) (3*m+3) (3*m+1) (digits4 (6*m+3) (3*m+3) (3*m+1) (4*m+2) (m) (m+1) (5*m+3)) := by
  apply radix_certificate <;> try omega
  · unfold Canonical
    omega
  · unfold Lex3
    omega
  · intro r s u v hr hs hc hD hE
    exact carry_coverage.residue3 m r s u v hm hr hs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hD hE
  · intro A T W hAl hAh hTl hTh hWl hWh hfit
    have hh := noShift_by_drift hm drift3 hAl hAh hTl hTh hWl hWh
    exact (by simpa only [one_mul,add_zero] using hh : ¬ FitsShift (6*m+3) (3*m+3) (3*m+1) (4*m+2) (m) (m+1) (5*m+3) A T W) hfit

set_option maxHeartbeats 3000000 in
private lemma end_certificate_4 (m : ℤ) (hm : 1 ≤ m) :
    EndCertificate (6*m+4) (3*m+3) (3*m+2) (digits4 (6*m+4) (3*m+3) (3*m+2) (4*m+3) (m) (m+1) (m+2)) := by
  apply radix_certificate <;> try omega
  · unfold Canonical
    omega
  · unfold Lex3
    omega
  · intro r s u v hr hs hc hD hE
    exact carry_coverage.residue4 m r s u v hm hr hs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hD hE
  · intro A T W hAl hAh hTl hTh hWl hWh hfit
    have hh := noShift_by_drift hm drift4 hAl hAh hTl hTh hWl hWh
    exact (by simpa only [one_mul,add_zero] using hh : ¬ FitsShift (6*m+4) (3*m+3) (3*m+2) (4*m+3) (m) (m+1) (m+2) A T W) hfit

set_option maxHeartbeats 3000000 in
private lemma end_certificate_5 (m : ℤ) (hm : 0 ≤ m) :
    EndCertificate (6*m+5) (3*m+4) (3*m+2) (digits4 (6*m+5) (3*m+4) (3*m+2) (4*m+3) (m+1) (m+1) (5*m+5)) := by
  apply radix_certificate <;> try omega
  · unfold Canonical
    omega
  · unfold Lex3
    omega
  · intro r s u v hr hs hc hD hE
    exact carry_coverage.residue5 m r s u v hm hr hs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hD hE
  · intro A T W hAl hAh hTl hTh hWl hWh hfit
    have hh := noShift_by_drift hm drift5 hAl hAh hTl hTh hWl hWh
    exact (by simpa only [one_mul,add_zero] using hh : ¬ FitsShift (6*m+5) (3*m+4) (3*m+2) (4*m+3) (m+1) (m+1) (5*m+5) A T W) hfit

private lemma obstruction1 {n k  : ℕ} :
    Obstruction n {1} k ↔
      ∃ q a : ℤ, 0 < q ∧ Fits n q a 0 0 0 ∧
        a = q*k := by
  unfold Obstruction Fits
  constructor
  · rintro ⟨q,δ,hq,hp,hn,he⟩
    refine ⟨q, δ 1,hq,⟨?_,?_⟩,?_⟩
    · simpa [add_assoc, add_left_comm, add_comm] using hp
    · simpa [add_assoc, add_left_comm, add_comm] using hn
    · simpa [add_assoc, add_left_comm, add_comm] using he
  · rintro ⟨q,a,hq,⟨hp,hn⟩,he⟩
    let δ (x : ℕ) : ℤ := if x = 1 then a else 0
    refine ⟨q,δ,hq,?_,?_,?_⟩
    · simpa [δ,add_assoc, add_left_comm, add_comm] using hp
    · simpa [δ,add_assoc, add_left_comm, add_comm] using hn
    · simpa [δ,add_assoc, add_left_comm, add_comm] using he

private lemma obstruction2 {n k b₀ : ℕ} (h0 : 1 < b₀) :
    Obstruction n {b₀, 1} k ↔
      ∃ q a b : ℤ, 0 < q ∧ Fits n q a b 0 0 ∧
        a + b * (b₀ : ℤ) = q*k := by
  unfold Obstruction Fits
  have ne01 : 1 ≠ b₀ := by omega
  constructor
  · rintro ⟨q,δ,hq,hp,hn,he⟩
    refine ⟨q, δ 1, δ b₀,hq,⟨?_,?_⟩,?_⟩
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01] using hp
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01] using hn
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01] using he
  · rintro ⟨q,a,b,hq,⟨hp,hn⟩,he⟩
    let δ (x : ℕ) : ℤ := if x = 1 then a else if x = b₀ then b else 0
    refine ⟨q,δ,hq,?_,?_,?_⟩
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01] using hp
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01] using hn
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01] using he

private lemma obstruction3 {n k b₀ c₀ : ℕ} (h0 : 1 < b₀) (h1 : b₀ < c₀) :
    Obstruction n {c₀, b₀, 1} k ↔
      ∃ q a b c : ℤ, 0 < q ∧ Fits n q a b c 0 ∧
        a + b * (b₀ : ℤ) + c * (c₀ : ℤ) = q*k := by
  unfold Obstruction Fits
  have ne01 : 1 ≠ b₀ := by omega
  have ne02 : 1 ≠ c₀ := by omega
  have ne12 : b₀ ≠ c₀ := by omega
  constructor
  · rintro ⟨q,δ,hq,hp,hn,he⟩
    refine ⟨q, δ 1, δ b₀, δ c₀,hq,⟨?_,?_⟩,?_⟩
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne12, Ne.symm ne12] using hp
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne12, Ne.symm ne12] using hn
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne12, Ne.symm ne12] using he
  · rintro ⟨q,a,b,c,hq,⟨hp,hn⟩,he⟩
    let δ (x : ℕ) : ℤ := if x = 1 then a else if x = b₀ then b else if x = c₀ then c else 0
    refine ⟨q,δ,hq,?_,?_,?_⟩
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne12, Ne.symm ne12] using hp
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne12, Ne.symm ne12] using hn
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne12, Ne.symm ne12] using he

private lemma obstruction4 {n k b₀ c₀ d₀ : ℕ} (h0 : 1 < b₀) (h1 : b₀ < c₀) (h2 : c₀ < d₀) :
    Obstruction n {d₀, c₀, b₀, 1} k ↔
      ∃ q a b c d : ℤ, 0 < q ∧ Fits n q a b c d ∧
        a + b * (b₀ : ℤ) + c * (c₀ : ℤ) + d * (d₀ : ℤ) = q*k := by
  unfold Obstruction Fits
  have ne01 : 1 ≠ b₀ := by omega
  have ne02 : 1 ≠ c₀ := by omega
  have ne03 : 1 ≠ d₀ := by omega
  have ne12 : b₀ ≠ c₀ := by omega
  have ne13 : b₀ ≠ d₀ := by omega
  have ne23 : c₀ ≠ d₀ := by omega
  constructor
  · rintro ⟨q,δ,hq,hp,hn,he⟩
    refine ⟨q, δ 1, δ b₀, δ c₀, δ d₀,hq,⟨?_,?_⟩,?_⟩
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne03, Ne.symm ne03, ne12, Ne.symm ne12, ne13, Ne.symm ne13, ne23, Ne.symm ne23] using hp
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne03, Ne.symm ne03, ne12, Ne.symm ne12, ne13, Ne.symm ne13, ne23, Ne.symm ne23] using hn
    · simpa [add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne03, Ne.symm ne03, ne12, Ne.symm ne12, ne13, Ne.symm ne13, ne23, Ne.symm ne23] using he
  · rintro ⟨q,a,b,c,d,hq,⟨hp,hn⟩,he⟩
    let δ (x : ℕ) : ℤ := if x = 1 then a else if x = b₀ then b else if x = c₀ then c else if x = d₀ then d else 0
    refine ⟨q,δ,hq,?_,?_,?_⟩
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne03, Ne.symm ne03, ne12, Ne.symm ne12, ne13, Ne.symm ne13, ne23, Ne.symm ne23] using hp
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne03, Ne.symm ne03, ne12, Ne.symm ne12, ne13, Ne.symm ne13, ne23, Ne.symm ne23] using hn
    · simpa [δ,add_assoc, add_left_comm, add_comm, ne01, Ne.symm ne01, ne02, Ne.symm ne02, ne03, Ne.symm ne03, ne12, Ne.symm ne12, ne13, Ne.symm ne13, ne23, Ne.symm ne23] using he

open OMA.S_oeis_a369818

private lemma greedy_first (n : ℕ) : greedy n 1 = [0] := by
  have good : IsBn n {0} := by
    have h : NoRelation n ∅ := by simp [NoRelation]
    simpa [IsBn] using (noRelation_iff n ∅ (by simp)).mp h
  have least : IsLeast {m : ℕ | (∀ x ∈ ([] : List ℕ), x < m) ∧
      IsBn n (insert m ([] : List ℕ).toFinset)} 0 := by
    exact ⟨by simpa using good, fun _ _ => Nat.zero_le _⟩
  change [sInf {m : ℕ | (∀ x ∈ ([] : List ℕ), x < m) ∧
    IsBn n (insert m ([] : List ℕ).toFinset)}] = [0]
  rw [least.csInf_eq]

private lemma greedy_append {n stage w : ℕ} {L : List ℕ} {S : Finset ℕ}
    (hg : greedy n stage = L) (hL : L.toFinset = insert 0 S) (hS : 0 ∉ S)
    (large : ∀ x ∈ L, x < w) (oldGood : NoRelation n S)
    (valid : ¬ Obstruction n S w)
    (earlier : ∀ k, (∀ x ∈ L, x < k) → k < w → Obstruction n S k) :
    greedy n (stage + 1) = L ++ [w] ∧ NoRelation n (insert w S) := by
  have zero_in : 0 ∈ L := List.mem_toFinset.mp (hL ▸ Finset.mem_insert_self 0 S)
  have wnot : w ∉ S := by
    intro h
    exact (lt_irrefl w) (large w (List.mem_toFinset.mp (hL ▸ Finset.mem_insert_of_mem h)))
  have w0 : w ≠ 0 := (large 0 zero_in).ne'
  have hnew := (noRelation_insert (hk := wnot) oldGood).mpr valid
  have fits (k : ℕ) (hk : ∀ x ∈ L, x < k) :
      IsBn n (insert k L.toFinset) ↔ NoRelation n (insert k S) := by
    rw [hL, Finset.insert_comm]
    have h : 0 ∉ insert k S := by
      simp [hS, (hk 0 zero_in).ne]
    exact (noRelation_iff n (insert k S) h).symm
  have least : IsLeast {m : ℕ | (∀ x ∈ L, x < m) ∧ IsBn n (insert m L.toFinset)} w := by
    refine ⟨⟨large,(fits w large).mpr hnew⟩,?_⟩
    rintro k ⟨hk,hBn⟩
    by_contra! hlt
    have hkS : k ∉ S := by
      intro hh
      exact (lt_irrefl k) (hk k (List.mem_toFinset.mp (hL ▸ Finset.mem_insert_of_mem hh)))
    exact ((noRelation_insert (hk := hkS) oldGood).mp ((fits k hk).mp hBn)) (earlier k hk hlt)
  constructor
  · rw [greedy,hg,least.csInf_eq]
  · exact hnew

private lemma greedy_prefix (N : ℕ) (hn : 0 < N) :
    let n : ℤ := N
    let j : ℤ := n / 2
    let h : ℤ := n - j + 1
    let b := (B n).toNat
    let c := (C n).toNat
    let d := (D n h j).toNat
    greedy N 5 = [0,1,b,c,d] ∧ NoRelation N {d,c,b,1} := by
  dsimp only
  let n : ℤ := N
  let j : ℤ := n/2
  let h : ℤ := n-j+1
  let b := (B n).toNat
  let c := (C n).toNat
  let d := (D n h j).toNat
  change greedy N 5 = [0,1,b,c,d] ∧ NoRelation N {d,c,b,1}
  have hn' : 1 ≤ n := by dsimp [n]; omega
  have hj : 2*j ≤ n ∧ n ≤ 2*j+1 := by dsimp [j]; omega
  obtain ⟨_,hBC,hCD,_⟩ := weights hn' hj (show h=n-j+1 by rfl)
  have hB : 1 < B n := by unfold B; omega
  have cb : (b : ℤ) = B n := by dsimp [b]; omega
  have cc : (c : ℤ) = C n := by dsimp [c]; omega
  have cd : (d : ℤ) = D n h j := by dsimp [d]; omega
  have hb : 1 < b := by omega
  have hc : b < c := by omega
  have hd : c < d := by omega
  have hnil : NoRelation N ∅ := by simp [NoRelation]
  have ⟨g2,S2⟩ := greedy_append (S := ∅) (w := 1) (greedy_first N)
    (by simp) (by simp) (by simp) hnil
    (by rintro ⟨q,_,hq,_,_,he⟩; simp at he; omega)
    (by intro k hk hlt; have hk' := hk 0 (by simp); omega)
  have ⟨g3,S3⟩ := greedy_append (S := {1}) (w := b) g2
    (by simp) (by simp) (by simpa using ⟨show 0 < b by omega,hb⟩) S2
    (by
      rw [obstruction1]
      rintro ⟨q,a,hq,hf,he⟩
      rw [cb] at he
      obtain ⟨_,ha,_⟩ := fits_bounds hq.le hf
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (show 0 ≤ B n by omega)
      unfold B at *
      omega)
    (by
      intro k _ hlt
      rw [obstruction1]
      refine ⟨1,k,by omega,?_,by simp⟩
      unfold Fits
      rw [show (N : ℤ) = n by rfl]
      unfold B at cb
      omega)
  have ⟨g4,S4⟩ := greedy_append (S := {b,1}) (w := c) g3
    (by ext x; simp [or_assoc,or_comm]) (by simp [show 0 ≠ b by omega])
    (by simp; omega) S3
    (by
      rw [obstruction2 hb]
      rintro ⟨q,A,K,hq,hf,he⟩
      rw [cb,cc] at he
      have hf' : Fits n q A K 0 0 := hf
      have bound := (weighted_bound hq.le hf'
        (x := 1) (y := B n) (z := 0) (w := 0) (M := B n)
        zero_le_one (by omega) le_rfl le_rfl hB.le le_rfl (by omega) (by omega)).2
      simp only [mul_one,mul_zero,add_zero] at bound
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (show 0 ≤ C n by omega)
      simp only [one_mul] at hm
      have hC : n*B n < C n := by unfold C; omega
      omega)
    (by
      intro k hk hlt
      have hk' : b < k := hk b (by simp)
      rw [obstruction2 hb]
      obtain ⟨A,K,hFit,he⟩ := before_C hn' (k := k) (by omega) (by omega)
      exact ⟨1,A,K,by omega,hFit,by simpa [cb] using he⟩)
  have ⟨g5,S5⟩ := greedy_append (S := {c,b,1}) (w := d) g4
    (by ext x; simp [or_assoc,or_comm]) (by simp [show 0 ≠ b by omega,show 0 ≠ c by omega])
    (by simp; omega) S4
    (by
      rw [obstruction3 hb hc]
      rintro ⟨q,A,K,M,hq,hFit,he⟩
      rw [cb,cc,cd] at he
      exact no_relation_D hn' hj rfl hq hFit he)
    (by
      intro k hk hlt
      have hk' : c < k := hk c (by simp)
      rw [obstruction3 hb hc]
      obtain ⟨A,K,M,hFit,he⟩ := before_D (h := h) (j := j) hn' hj rfl (k := k) (by omega) (by omega)
      exact ⟨1,A,K,M,by omega,hFit,by simpa [cb,cc] using he⟩)
  exact ⟨g5,S5⟩

private lemma greedy_from_certificate (N : ℕ) {E : ℤ} (hn : 0 < N)
    (cert : EndCertificate (N : ℤ) ((N : ℤ) - (N : ℤ)/2 + 1) ((N : ℤ)/2) E) :
    a N = E.toNat := by
  let n : ℤ := N
  let j : ℤ := n/2
  let h : ℤ := n-j+1
  let b := (B n).toNat
  let c := (C n).toNat
  let d := (D n h j).toNat
  let e := E.toNat
  change a N = e
  have hn' : 1 ≤ n := by dsimp [n]; omega
  have hj : 2*j ≤ n ∧ n ≤ 2*j+1 := by dsimp [j]; omega
  have cert' : EndCertificate n h j E := cert
  obtain ⟨hE,hgood,hbad⟩ := cert'
  obtain ⟨_,hBC,hCD,_⟩ := weights hn' hj (show h=n-j+1 by rfl)
  have hB : 1 < B n := by unfold B; omega
  have cb : (b : ℤ) = B n := by dsimp [b]; omega
  have cc : (c : ℤ) = C n := by dsimp [c]; omega
  have cd : (d : ℤ) = D n h j := by dsimp [d]; omega
  have ce : (e : ℤ) = E := by dsimp [e]; omega
  have hb : 1 < b := by omega
  have hc : b < c := by omega
  have hd : c < d := by omega
  have he : d < e := by omega
  obtain ⟨g5,S5⟩ := greedy_prefix N hn
  change greedy N 5 = [0,1,b,c,d] at g5
  change NoRelation N {d,c,b,1} at S5
  have ⟨g6,_⟩ := greedy_append (S := {d,c,b,1}) (w := e) g5
    (by ext x; simp [or_assoc,or_comm]) (by simp [show 0 ≠ b by omega,show 0 ≠ c by omega,show 0 ≠ d by omega])
    (by simp; omega) S5
    (by
      rw [obstruction4 hb hc hd]
      rintro ⟨q,A,K,M,P,hq,hFit,hr⟩
      rw [cb,cc,cd,ce] at hr
      exact hgood q A K M P hq hFit hr)
    (by
      intro k hk hlt
      have hdk : d < k := hk d (by simp)
      rw [obstruction4 hb hc hd]
      obtain ⟨A,K,M,P,hFit,hval⟩ := hbad (k : ℤ) (by omega) (by omega)
      exact ⟨1,A,K,M,P,by omega,hFit,by simpa [cb,cc,cd] using hval⟩)
  unfold a
  rw [g6]
  rfl

private lemma one_value : a 1 = 5 := by
  apply greedy_from_certificate 1 (E := 5) (by decide)
  change EndCertificate 1 2 0 5
  constructor
  · norm_num [D,C,B]
  · intro q A K M P hq hFit he
    have bounded := (weighted_bound hq.le hFit
      (x := 1) (y := 2) (z := 3) (w := 4) (M := 4)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2
    norm_num [D,C,B] at he bounded
    omega
  · intro k hk he
    norm_num [D,C,B] at hk
    obtain rfl : k = 4 := by omega
    exact ⟨0,0,0,1,by norm_num [Fits],by norm_num [D,C,B]⟩

private noncomputable def quartic (a b c d : ℚ) : Polynomial ℚ :=
  Polynomial.C a + Polynomial.C b * Polynomial.X^1 + Polynomial.C c * Polynomial.X^2 +
    Polynomial.C d * Polynomial.X^3 + Polynomial.C 432 * Polynomial.X^4

private lemma degree_quartic (a b c d : ℚ) : (quartic a b c d).natDegree = 4 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold quartic
    repeat apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    all_goals
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
  · norm_num [quartic,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]

private lemma leading_quartic (a b c d : ℚ) : (quartic a b c d).leadingCoeff = 432 := by
  rw [← Polynomial.coeff_natDegree,degree_quartic]
  norm_num [quartic,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]

private lemma eval_quartic (A K M P x : ℚ) :
    (quartic A K M P).eval x = A + K*x + M*x^2 + P*x^3 + 432*x^4 := by
  simp [quartic]

private lemma eval_residue_1 (m : ℕ) :
    (a (6*m+1) : ℚ) = (quartic 5 44 204 468).eval (m : ℚ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · change (a 1 : ℚ) = _
    rw [one_value]
    norm_num [eval_quartic]
  let M : ℤ := (m : ℕ)
  let E : ℤ := digits4 (6*M+1) (3*M+2) (3*M+0) (4*M) (M+1) (M) (5*M+2)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hc := end_certificate_1 M hM
  have hn : ((6*m+1 : ℕ) : ℤ) = 6*M+1 := by
    dsimp [M]
  have hj : ((6*m+1 : ℕ) : ℤ)/2 = 3*M+0 := by rw [hn]; omega
  have hh : ((6*m+1 : ℕ) : ℤ) - ((6*m+1 : ℕ) : ℤ)/2 + 1 = 3*M+2 := by
    rw [hj,hn]
    omega
  have hcert : EndCertificate ((6*m+1 : ℕ) : ℤ)
      (((6*m+1 : ℕ) : ℤ) - ((6*m+1 : ℕ) : ℤ)/2 + 1) (((6*m+1 : ℕ) : ℤ)/2) E := by
    rw [hh,hj,hn]
    exact hc
  have hnE : 0 ≤ E := by
    have hc' := hc.greater
    have w := weights (n := 6*M+1) (h := 3*M+2) (j := 3*M+0)
      (by omega) (by omega) (by omega)
    change D _ _ _ < E at hc'
    obtain ⟨w1,w2,w3,_⟩ := w
    omega
  rw [greedy_from_certificate (6*m+1) (by omega) hcert, eval_quartic]
  have hcast : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hnE
  rw [← Int.cast_natCast, hcast]
  unfold E M digits4 digits3 D C B
  push_cast
  ring

private lemma eval_residue_2 (m : ℕ) :
    (a (6*m+2) : ℚ) = (quartic 20 158 492 720).eval (m : ℚ) := by
  let M : ℤ := (m : ℕ)
  let E : ℤ := digits4 (6*M+2) (3*M+2) (3*M+1) (4*M+1) (M+1) (M) (M+1)
  have hM : 0 ≤ M := by dsimp [M]; omega
  have hc := end_certificate_2 M hM
  have hn : ((6*m+2 : ℕ) : ℤ) = 6*M+2 := by
    dsimp [M]
  have hj : ((6*m+2 : ℕ) : ℤ)/2 = 3*M+1 := by rw [hn]; omega
  have hh : ((6*m+2 : ℕ) : ℤ) - ((6*m+2 : ℕ) : ℤ)/2 + 1 = 3*M+2 := by
    rw [hj,hn]
    omega
  have hcert : EndCertificate ((6*m+2 : ℕ) : ℤ)
      (((6*m+2 : ℕ) : ℤ) - ((6*m+2 : ℕ) : ℤ)/2 + 1) (((6*m+2 : ℕ) : ℤ)/2) E := by
    rw [hh,hj,hn]
    exact hc
  have hnE : 0 ≤ E := by
    have hc' := hc.greater
    have w := weights (n := 6*M+2) (h := 3*M+2) (j := 3*M+1)
      (by omega) (by omega) (by omega)
    change D _ _ _ < E at hc'
    obtain ⟨w1,w2,w3,_⟩ := w
    omega
  rw [greedy_from_certificate (6*m+2) (by omega) hcert, eval_quartic]
  have hcast : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hnE
  rw [← Int.cast_natCast, hcast]
  unfold E M digits4 digits3 D C B
  push_cast
  ring

private lemma eval_residue_3 (m : ℕ) :
    (a (6*m+3) : ℚ) = (quartic 71 444 1056 1116).eval (m : ℚ) := by
  let M : ℤ := (m : ℕ)
  let E : ℤ := digits4 (6*M+3) (3*M+3) (3*M+1) (4*M+2) (M) (M+1) (5*M+3)
  have hM : 0 ≤ M := by dsimp [M]; omega
  have hc := end_certificate_3 M hM
  have hn : ((6*m+3 : ℕ) : ℤ) = 6*M+3 := by
    dsimp [M]
  have hj : ((6*m+3 : ℕ) : ℤ)/2 = 3*M+1 := by rw [hn]; omega
  have hh : ((6*m+3 : ℕ) : ℤ) - ((6*m+3 : ℕ) : ℤ)/2 + 1 = 3*M+3 := by
    rw [hj,hn]
    omega
  have hcert : EndCertificate ((6*m+3 : ℕ) : ℤ)
      (((6*m+3 : ℕ) : ℤ) - ((6*m+3 : ℕ) : ℤ)/2 + 1) (((6*m+3 : ℕ) : ℤ)/2) E := by
    rw [hh,hj,hn]
    exact hc
  have hnE : 0 ≤ E := by
    have hc' := hc.greater
    have w := weights (n := 6*M+3) (h := 3*M+3) (j := 3*M+1)
      (by omega) (by omega) (by omega)
    change D _ _ _ < E at hc'
    obtain ⟨w1,w2,w3,_⟩ := w
    omega
  rw [greedy_from_certificate (6*m+3) (by omega) hcert, eval_quartic]
  have hcast : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hnE
  rw [← Int.cast_natCast, hcast]
  unfold E M digits4 digits3 D C B
  push_cast
  ring

private lemma eval_residue_5 (m : ℕ) :
    (a (6*m+5) : ℚ) = (quartic 366 1518 2376 1656).eval (m : ℚ) := by
  let M : ℤ := (m : ℕ)
  let E : ℤ := digits4 (6*M+5) (3*M+4) (3*M+2) (4*M+3) (M+1) (M+1) (5*M+5)
  have hM : 0 ≤ M := by dsimp [M]; omega
  have hc := end_certificate_5 M hM
  have hn : ((6*m+5 : ℕ) : ℤ) = 6*M+5 := by
    dsimp [M]
  have hj : ((6*m+5 : ℕ) : ℤ)/2 = 3*M+2 := by rw [hn]; omega
  have hh : ((6*m+5 : ℕ) : ℤ) - ((6*m+5 : ℕ) : ℤ)/2 + 1 = 3*M+4 := by
    rw [hj,hn]
    omega
  have hcert : EndCertificate ((6*m+5 : ℕ) : ℤ)
      (((6*m+5 : ℕ) : ℤ) - ((6*m+5 : ℕ) : ℤ)/2 + 1) (((6*m+5 : ℕ) : ℤ)/2) E := by
    rw [hh,hj,hn]
    exact hc
  have hnE : 0 ≤ E := by
    have hc' := hc.greater
    have w := weights (n := 6*M+5) (h := 3*M+4) (j := 3*M+2)
      (by omega) (by omega) (by omega)
    change D _ _ _ < E at hc'
    obtain ⟨w1,w2,w3,_⟩ := w
    omega
  rw [greedy_from_certificate (6*m+5) (by omega) hcert, eval_quartic]
  have hcast : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hnE
  rw [← Int.cast_natCast, hcast]
  unfold E M digits4 digits3 D C B
  push_cast
  ring

private lemma eval_residue_6 (m : ℕ) :
    (a (6*m+6) : ℚ) = (quartic 668 2371 3180 1908).eval (m : ℚ) := by
  let M : ℤ := (m+1 : ℕ)
  let E : ℤ := digits4 (6*M+0) (3*M+1) (3*M+0) (4*M) (M) (M) (M+1)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hc := end_certificate_0 M hM
  have hn : ((6*m+6 : ℕ) : ℤ) = 6*M+0 := by
    dsimp [M]
    ring
  have hj : ((6*m+6 : ℕ) : ℤ)/2 = 3*M+0 := by rw [hn]; omega
  have hh : ((6*m+6 : ℕ) : ℤ) - ((6*m+6 : ℕ) : ℤ)/2 + 1 = 3*M+1 := by
    rw [hj,hn]
    omega
  have hcert : EndCertificate ((6*m+6 : ℕ) : ℤ)
      (((6*m+6 : ℕ) : ℤ) - ((6*m+6 : ℕ) : ℤ)/2 + 1) (((6*m+6 : ℕ) : ℤ)/2) E := by
    rw [hh,hj,hn]
    exact hc
  have hnE : 0 ≤ E := by
    have hc' := hc.greater
    have w := weights (n := 6*M+0) (h := 3*M+1) (j := 3*M+0)
      (by omega) (by omega) (by omega)
    change D _ _ _ < E at hc'
    obtain ⟨w1,w2,w3,_⟩ := w
    omega
  rw [greedy_from_certificate (6*m+6) (by omega) hcert, eval_quartic]
  have hcast : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hnE
  rw [← Int.cast_natCast, hcast]
  unfold E M digits4 digits3 D C B
  push_cast
  ring

private lemma eval_residue_10 (m : ℕ) :
    (a (6*m+10) : ℚ) = (quartic 4448 9928 8316 3096).eval (m : ℚ) := by
  let M : ℤ := (m+1 : ℕ)
  let E : ℤ := digits4 (6*M+4) (3*M+3) (3*M+2) (4*M+3) (M) (M+1) (M+2)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hc := end_certificate_4 M hM
  have hn : ((6*m+10 : ℕ) : ℤ) = 6*M+4 := by
    dsimp [M]
    ring
  have hj : ((6*m+10 : ℕ) : ℤ)/2 = 3*M+2 := by rw [hn]; omega
  have hh : ((6*m+10 : ℕ) : ℤ) - ((6*m+10 : ℕ) : ℤ)/2 + 1 = 3*M+3 := by
    rw [hj,hn]
    omega
  have hcert : EndCertificate ((6*m+10 : ℕ) : ℤ)
      (((6*m+10 : ℕ) : ℤ) - ((6*m+10 : ℕ) : ℤ)/2 + 1) (((6*m+10 : ℕ) : ℤ)/2) E := by
    rw [hh,hj,hn]
    exact hc
  have hnE : 0 ≤ E := by
    have hc' := hc.greater
    have w := weights (n := 6*M+4) (h := 3*M+3) (j := 3*M+2)
      (by omega) (by omega) (by omega)
    change D _ _ _ < E at hc'
    obtain ⟨w1,w2,w3,_⟩ := w
    omega
  rw [greedy_from_certificate (6*m+10) (by omega) hcert, eval_quartic]
  have hcast : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hnE
  rw [← Int.cast_natCast, hcast]
  unfold E M digits4 digits3 D C B
  push_cast
  ring

end OMA.X_oeis_a369818


open OMA.S_oeis_a369818 OMA.X_oeis_a369818 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369818.main := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨quartic 5 44 204 468, degree_quartic _ _ _ _, leading_quartic _ _ _ _, eval_residue_1⟩
  · exact ⟨quartic 20 158 492 720, degree_quartic _ _ _ _, leading_quartic _ _ _ _, eval_residue_2⟩
  · exact ⟨quartic 71 444 1056 1116, degree_quartic _ _ _ _, leading_quartic _ _ _ _, eval_residue_3⟩
  · exact ⟨quartic 366 1518 2376 1656, degree_quartic _ _ _ _, leading_quartic _ _ _ _, eval_residue_5⟩
  · exact ⟨quartic 668 2371 3180 1908, degree_quartic _ _ _ _, leading_quartic _ _ _ _, eval_residue_6⟩
  · exact ⟨quartic 4448 9928 8316 3096, degree_quartic _ _ _ _, leading_quartic _ _ _ _, eval_residue_10⟩
