import OMAReductions.R_oeis_a109812_R2_H1_R2

-- Credit: @vavo
/-!
At the first visit to 2^k, consider the k low bits of consecutive triples,
starting the walk at zero. A bit omitted by the first pair either enters
at the third term or stays absent throughout the triple. The first cost
measures gains along the two parity subsequences. The second counts
overlapping gaps for each bit.

The key estimate is a cube edge bound. Among n distinct masks closed
under clearing bits, twice the total number of set bits in the first k
positions is at most
  n - 1 + ∑ i < k, max (n - 2^i) 0.
Splitting off the last bit proves this by convexity and doubling. Thus
bounded mean cost for the two local statistics gives a linear record
bound, which gives the required band mass with exponent one.

The submask observation is due to Rémy Sigrist (OEIS A109812).
We use the indexing lemmas of @JohannesDav's R2.
-/

namespace OMA.R_oeis_a109812_R2_H1_R2_H2_R1
open OMA.S_oeis_a109812 OMA.R_oeis_a109812_R2 Finset

private lemma cube_bound (d l : ℕ) (D : Finset ℕ)
    (hcD : ∀ x ∈ D, ∀ y : ℕ, y &&& x = y → y ∈ D) (hs : D.card ≤ 2^l) :
    2*(∑ x ∈ D, ∑ t ∈ range d, if x.testBit t then 1 else 0) ≤ (l+1)*D.card := by
  let envelope (k n : ℕ) := n-1 + ∑ i ∈ range k, (n-2^i)
  have env (k n : ℕ) : envelope (k+1) n = envelope k n + (n-2^k) := by
    simp [envelope,sum_range_succ, Nat.add_assoc]
  have doubled (k n : ℕ) :
      envelope (k+1) (2*n) = 2 * envelope k n + 2*n := by
    induction k with
    | zero => rw [env];simp [envelope];omega
    | succ k ih =>
      rw [env,ih,env k n,pow_succ]
      omega

  have convex (k a b : ℕ) (h : b ≤ a) :
      envelope k a + envelope k (2*b) ≤ envelope k (a+b) + envelope k b := by
    induction k with
    | zero => simp [envelope];omega
    | succ k ih =>
      simp only [env]
      omega

  have split_bound (k a b : ℕ) (h : b ≤ a) :
      envelope k a + envelope k b + 2*b ≤ envelope (k+1) (a+b) := by
    have hh := convex (k+1) a b h
    rw [doubled,env k a,env k b] at hh
    omega

  have upper (k n : ℕ) : envelope k n ≤ (k+1)*n := by
    induction k with
    | zero => simp [envelope]
    | succ k ih => rw [env,Nat.succ_mul (k+1)];exact Nat.add_le_add ih (Nat.sub_le ..)

  have flatten {l n : ℕ} (h : n ≤ 2^l) (s : ℕ) :
      envelope (l+s) n = envelope l n := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have : n ≤ 2^(l+s) := h.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      rw [Nat.add_succ,env,ih];omega

  let closed (s : Finset ℕ) := ∀ x ∈ s, ∀ y : ℕ, y &&& x = y → y ∈ s

  let half (s : Finset ℕ) (e : ℕ) := (s.filter fun x => x%2=e).image (·/2)

  have halves {z e : ℕ} (he : e < 2) {s : Finset ℕ} :
      z ∈ half s e ↔ 2*z+e ∈ s := by
    constructor
    · intro h
      obtain ⟨w,hw,hz⟩ := mem_image.mp h
      obtain ⟨hw,heq⟩ := mem_filter.mp hw
      rwa [show 2*z+e=w by omega]
    · intro h
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,by omega⟩,by omega⟩

  have subhalf {s : Finset ℕ} (hc : closed s) : half s 1 ⊆ half s 0 := by
    intro z hz
    rw [halves (by decide : 1 < 2)] at hz
    apply (halves (by decide : 0 < 2)).mpr
    apply hc _ hz
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and]
    cases t with
    | zero => simp [Nat.testBit_eq_decide_div_mod_eq]
    | succ t =>
      rw [Nat.testBit_succ,Nat.testBit_succ,show (2*z+0)/2=z by omega,show (2*z+1)/2=z by omega]
      simp

  have closedhalf {s : Finset ℕ} (hc : closed s) {e : ℕ} (he : e < 2) :
      closed (half s e) := by
    intro x hx y hy
    rw [halves he] at hx ⊢
    apply hc _ hx
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and]
    cases t with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
      simp [show (2*y+e)%2=e by omega,show (2*x+e)%2=e by omega]
    | succ t =>
      rw [Nat.testBit_succ,Nat.testBit_succ,show (2*y+e)/2=y by omega,show (2*x+e)/2=x by omega,
        ← Nat.testBit_and,hy]

  have combine (s : Finset ℕ) (f : ℕ → ℕ) :
      (∑ x ∈ s, f x) = (∑ x ∈ half s 0, f (2*x+0)) + ∑ x ∈ half s 1, f (2*x+1) := by
    have hh (e : ℕ) : (∑ x ∈ half s e, f (2*x+e)) = ∑ x ∈ s with x%2=e, f x := by
      unfold half
      rw [sum_image]
      · apply sum_congr rfl
        intro x hx
        have := (mem_filter.mp hx).2
        rw [show 2*(x/2)+e=x by omega]
      intro a ha b hb he
      change a/2=b/2 at he
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    rw [hh,hh]
    have h : s.filter (fun x => x%2=1) = s.filter (fun x => ¬x%2=0) := by
      exact filter_congr (fun x _ => by omega)
    rw [h,sum_filter_add_sum_filter_not]

  let wt (k x : ℕ) := ∑ t ∈ range k, if x.testBit t then 1 else 0
  have wt_step (k x : ℕ) : wt (k+1) x = wt k (x/2) + x%2 := by
    unfold wt
    rw [sum_range_succ']
    simp only [Nat.testBit_succ,Nat.testBit_eq_decide_div_mod_eq (i:=0)]
    simp only [pow_zero,Nat.div_one,decide_eq_true_eq]
    split <;> omega
  have bound (k : ℕ) (s : Finset ℕ) (hc : closed s) :
      2*(∑ x ∈ s, wt k x) ≤ envelope k s.card := by
    induction k generalizing s with
    | zero => simp [wt]
    | succ k ih =>
      have ha := ih _ (closedhalf hc (by decide : 0 < 2))
      have hb := ih _ (closedhalf hc (by decide : 1 < 2))
      have hn : s.card = (half s 0).card + (half s 1).card := by simpa using combine s (fun _ => 1)
      have h := split_bound k _ _ (card_le_card (subhalf hc))
      rw [hn,combine s]
      have h0 (x : ℕ) : wt (k+1) (2*x) = wt k x := by
        rw [wt_step,show (2*x)/2=x by omega,show (2*x)%2=0 by omega,Nat.add_zero]
      have h1 (x : ℕ) : wt (k+1) (2*x+1) = wt k x + 1 := by
        rw [wt_step,show (2*x+1)/2=x by omega,show (2*x+1)%2=1 by omega]
      simp [h0,h1,sum_add_distrib]
      omega
  have hu := bound d D hcD
  rcases le_total d l with h|h
  · exact hu.trans ((upper d _).trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [flatten hs] at hu
  exact hu.trans (upper _ _)

private lemma extend (n : ℕ) : terms (n+1) = terms n ++ [a (n+2)] := by
  rw [← indexed_last (n+1)]
  rw [terms]
  simp

private lemma next_value (n : ℕ) : a (n+2) =
    sInf {m : ℕ | 1 ≤ m ∧ m ∉ terms n ∧ m &&& a (n+1) = 0} := by
  have he := extend n
  rw [terms,indexed_last] at he
  exact (List.singleton_inj.mp (List.append_cancel_left he)).symm

private lemma chosen (n : ℕ) :
    1 ≤ a (n+2) ∧ a (n+2) ∉ terms n ∧ a (n+2) &&& a (n+1) = 0 := by
  let i := (terms n).sum + a (n+1)
  have hh : i < 2^i := Nat.lt_two_pow_self
  have hl : a (n+1) < 2^i := by unfold i at *; omega
  have aux : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.sum := by
    intro w
    induction w with
    | nil => simp
    | cons z w ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with e|e
      · omega
      · have := ih x e; omega
  have ha : 2^i ∉ terms n := by
    intro h
    have := aux _ _ h
    unfold i at *
    omega
  rw [next_value]
  refine Nat.sInf_mem (s:={m : ℕ | 1 ≤ m ∧ m ∉ terms n ∧ m &&& a (n+1) = 0})
    ⟨2^i, Nat.two_pow_pos _, ha, ?_⟩
  have ht := Nat.and_lt_two_pow (2^i) hl
  rw [← Nat.mod_eq_of_lt ht,Nat.and_mod_two_pow,Nat.mod_self,Nat.zero_and]

private lemma down {n x z : ℕ} (hx : x ∈ terms n) (hz : 0 < z) (hs : z &&& x = z) :
    z ∈ terms n := by
  have hle : z ≤ x := hs.ge.trans Nat.and_le_right
  induction n with
  | zero =>
    simp only [terms,List.mem_singleton] at hx ⊢
    omega
  | succ n ih =>
    rw [extend,List.mem_append,List.mem_singleton] at hx ⊢
    rcases hx with h|h
    · exact .inl (ih h)
    subst x
    by_cases hz' : z = a (n+2)
    · exact .inr hz'
    left
    by_contra hm
    have hd : z &&& a (n+1) = 0 := by
      rw [←hs,Nat.and_assoc,(chosen n).2.2,Nat.and_zero]
    apply hz'
    refine le_antisymm hle ?_
    rw [next_value]
    exact Nat.sInf_le (s:={m : ℕ | 1 ≤ m ∧ m ∉ terms n ∧ m &&& a (n+1) = 0}) ⟨hz,hm,hd⟩

private lemma occurs {n x : ℕ} (hx : x ∈ terms n) : ∃ k ≤ n, a (k+1) = x := by
  induction n with
  | zero =>
    simp [terms] at hx
    exact ⟨0,le_rfl,hx.symm⟩
  | succ n ih =>
    rw [extend,List.mem_append,List.mem_singleton] at hx
    rcases hx with h|h
    · obtain ⟨k,hk,e⟩ := ih h
      exact ⟨k,by omega,e⟩
    exact ⟨n+1,le_rfl,h.symm⟩

private lemma count (n : ℕ) : (insert 0 (terms n).toFinset).card = n+2 := by
  induction n with
  | zero => change (insert 0 ([1] : List ℕ).toFinset).card = 2; decide
  | succ n ih =>
    have h : a (n+2) ∉ insert 0 (terms n).toFinset := by
      simp only [mem_insert,List.mem_toFinset,not_or]
      exact ⟨Nat.ne_of_gt (show 0 < a (n+2) from (chosen n).1),(chosen n).2.1⟩
    have e : insert 0 (terms (n+1)).toFinset = insert (a (n+2)) (insert 0 (terms n).toFinset) := by
      rw [extend]
      ext x
      simp only [mem_insert,List.mem_toFinset,List.mem_append,List.mem_singleton]
      tauto
    rw [e,card_insert_of_notMem h,ih]

private lemma record (b : ℕ → ℕ) (hz : b 0 = 0) (hb : ∀ j, b (j+1) = a (j+1))
    (k N A B : ℕ) (hp : b N = 2^k)
    (gain : (∑ j ∈ range N, ∑ t ∈ range k,
      if (b j).testBit t = false ∧ (b (j+2)).testBit t = true then 1 else 0) ≤ A*N)
    (gap : (∑ j ∈ range N, ∑ t ∈ range k,
      if (b j).testBit t = false ∧ (b (j+1)).testBit t = false ∧
        (b (j+2)).testBit t = false then 1 else 0) ≤ B*N) :
    2^k ≤ 2^(A+B+2)*N := by
  let w (x : ℕ) := ∑ t ∈ range k, if x.testBit t then 1 else 0
  have hn : 0 < N := by
    by_contra! h
    rw [show N = 0 by omega,hz] at hp
    exact (Nat.two_pow_pos k).ne hp
  have endw : w (b N) = 0 := by
    apply sum_eq_zero
    intro t ht
    have := (mem_range.mp ht).ne'
    simp [hp,this]
  have hw : w (b 0) = 0 := by simp [hz,w]
  have eq := sum_range_succ' (fun j => w (b j)) N
  rw [sum_range_succ,endw,hw,Nat.add_zero,Nat.add_zero] at eq
  have htotal : k*N ≤ (A+B)*N + 2*∑ j ∈ range N, w (b j) := by
    rw [Nat.add_mul,Nat.two_mul,eq]
    conv => rhs; arg 2; arg 1; rw [← eq]
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add gain gap) _)
    have hsum : k*N = ∑ _j ∈ range N, ∑ _t ∈ range k, 1 := by simp [Nat.mul_comm]
    rw [hsum]
    simp only [w,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro t _
    cases (b j).testBit t <;> cases (b (j+1)).testBit t <;>
      cases (b (j+2)).testBit t <;> decide
  have hpre (m : ℕ) : (range (m+2)).image b = insert 0 (terms m).toFinset := by
    induction m with
    | zero =>
      rw [range_add_one,range_add_one,image_insert,image_insert,hz,hb]
      change insert 1 (insert 0 ((range 0).image b)) = insert 0 ([1] : List ℕ).toFinset
      rw [range_zero,image_empty]
      decide
    | succ m ih =>
      rw [range_add_one,image_insert,show m.succ+1=m+2 by omega,ih,hb,extend]
      ext x
      simp only [mem_insert,List.mem_toFinset,List.mem_append,List.mem_singleton]
      tauto
  have casesN : N = 1 ∨ ∃ m, N = m+2 := by
    by_cases h : N = 1
    · exact .inl h
    exact .inr ⟨N-2,by omega⟩
  have sized : ((range N).image b).card = N := by
    obtain rfl|⟨m,rfl⟩ := casesN
    · simp
    rw [hpre,count]
  have inj : Set.InjOn b (range N) := card_image_iff.mp (by simpa using sized)
  have hc : ∀ x ∈ (range N).image b, ∀ y : ℕ, y &&& x = y → y ∈ (range N).image b := by
    obtain h|⟨m,h⟩ := casesN
    · simp [h,hz]
    rw [h,hpre]
    intro x hx y hy
    by_cases h0 : y = 0
    · exact mem_insert.mpr (.inl h0)
    rw [mem_insert,List.mem_toFinset] at hx ⊢
    rcases hx with rfl|hx
    · rw [Nat.and_zero] at hy;exact False.elim (h0 hy.symm)
    exact .inr (down hx (Nat.pos_of_ne_zero h0) hy)
  by_cases hk : k ≤ A+B+2
  · exact (Nat.pow_le_pow_right (by decide : 0<2) hk).trans (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
  rw [hl,pow_add]
  apply Nat.mul_le_mul_left
  by_contra! bad
  have hu := cube_bound k l _ hc (by rw [sized];exact bad.le)
  rw [sized,sum_image inj,Nat.succ_mul l] at hu
  change 2*(∑ j ∈ range N, w (b j)) ≤ l*N + N at hu
  rw [show k*N=(A+B)*N+2*N+l*N by rw [hl,Nat.add_mul,Nat.add_mul]] at htotal
  omega

/-- Bounded mean number of newly set bits two steps later. -/
def H1 : Prop :=
  let b := fun j : ℕ => if j = 0 then 0 else a j
  ∃ A : ℕ, ∀ k N : ℕ, b N = 2^k →
    (∑ j ∈ range N, ∑ t ∈ range k,
      if (b j).testBit t = false ∧ (b (j+2)).testBit t = true then 1 else 0) ≤ A*N

/-- Bounded mean number of bits omitted throughout a triple. -/
def H2 : Prop :=
  let b := fun j : ℕ => if j = 0 then 0 else a j
  ∃ B : ℕ, ∀ k N : ℕ, b N = 2^k →
    (∑ j ∈ range N, ∑ t ∈ range k,
      if (b j).testBit t = false ∧ (b (j+1)).testBit t = false ∧
        (b (j+2)).testBit t = false then 1 else 0) ≤ B*N

theorem main : H1 → H2 → OMA.R_oeis_a109812_R2_H1_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let b := fun j : ℕ => if j = 0 then 0 else a j
  have hb (j : ℕ) : b (j+1) = a (j+1) := by simp [b]
  let L := 2^(A+B+2)
  have hl : 0 < L := Nat.two_pow_pos _
  refine ⟨2*L,1,by omega,by decide,?_⟩
  intro k n hp hn
  obtain ⟨j,hj,e⟩ := occurs hp
  have h : b (j+1) = 2^k := (hb j).trans e
  have ha : 2^k ≤ L*(n+1) :=
    (record b rfl hb k (j+1) A B h (hA k (j+1) h) (hB k (j+1) h)).trans
      (Nat.mul_le_mul_left _ (by omega))
  let big := (terms n).toFinset.filter fun x => 2^k ≤ 2*L*x
  have hs : insert 0 (terms n).toFinset ⊆ range ((n+2)/2) ∪ big := by
    intro x hx
    by_cases h : 2^k ≤ 2*L*x
    · apply mem_union_right
      rw [mem_insert] at hx
      rcases hx with rfl|hx
      · have := Nat.two_pow_pos k;rw [Nat.mul_zero] at h;omega
      exact mem_filter.mpr ⟨hx,h⟩
    apply mem_union_left
    have hu : L*(2*x) < L*(n+1) := by
      rw [← Nat.mul_assoc,Nat.mul_comm L 2]
      exact lt_of_lt_of_le (lt_of_not_ge h) ha
    have := Nat.lt_of_mul_lt_mul_left hu
    exact mem_range.mpr (by omega)
  have hd := (card_le_card hs).trans (card_union_le ..)
  rw [count,card_range] at hd
  have hh : n+1 ≤ 2*big.card := by omega
  rw [pow_one,pow_two]
  calc
    _ ≤ 2^k * (2*big.card) := Nat.mul_le_mul hn hh
    _ ≤ 2^k * (2*(L*big.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ hl))
    _ = _ := by dsimp [big];ac_rfl

end OMA.R_oeis_a109812_R2_H1_R2_H2_R1
