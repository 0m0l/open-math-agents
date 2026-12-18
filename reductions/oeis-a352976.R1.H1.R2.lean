import OMAReductions.R_oeis_a352976_R1

/-!
# Growth and prime values in A352976

The reference for a new term is the larger of its two predecessors. The
sequence satisfies the unconditional bound `a n ≤ 1200*n`. The proof adapts
the interval of multiples used by Lagarias, Rains and Sloane for the classical
EKG sequence (The EKG Sequence, section 5, https://arxiv.org/abs/math/0204011).
Two features of the maximum rule matter here. A reference can produce up to
two children. A child in the top part of the interval cannot have come from
a reference divisible by two or three. A second-moment count then bounds
the number of distinct integers already used by the generating primes.

The value set has natural density one. Its complement has finite reciprocal
sum. Even the primes dividing arbitrarily late references have divergent
reciprocal sum, and all multiples of each such prime occur by the parent
reduction. Consequently the reciprocal sum of the prime-valued terms diverges.

If even references end, every sufficiently large prime term p must come just
after a term of size at least 15p. Its predecessor must have two distinct
odd prime factors other than p. One allowed the predecessor to be chosen,
and the other allows the term after p to be chosen before 2p. The absence
of consecutive descents was suggested by 7fff-zip in the parent problem notes.

The two open estimates below concern the index of a prime term and the size
of its predecessor. Each permits its exceptional set to contribute up to
one third of the total reciprocal weight of prime terms plus a fixed
constant. Together those sets would have to carry the entire divergent
sum if even references ended.
-/

namespace OMA.R_oeis_a352976_R1_H1_R2
open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1

lemma selected (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < (a (n+3)).gcd ((max (a (n+2)) (a (n+1)))) :=
  ⟨(spec_aux n (two_le_max n)).1,(spec_aux n (two_le_max n)).2.1,(spec_aux n (two_le_max n)).2.2.1⟩

lemma candidate {n p x : ℕ} (hp : p.Prime) (hx : 0 < x) (free : x ∉ terms n)
    (hc : p ∣ (max (a (n+2)) (a (n+1)))) (hd : p ∣ x) : a (n+3) ≤ x := by
  apply (spec_aux n (two_le_max n)).2.2.2 x hx free
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hd hc))

lemma shared (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ (max (a (n+2)) (a (n+1))) ∧ p ∣ a (n+3) ∧ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (selected n).2.2.ne'
  have hc := hd.trans (Nat.gcd_dvd_right _ _)
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hc,hv,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := (mem_terms n p).mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+3,by omega,le_rfl,le_antisymm (candidate hp hp.pos used hc dvd_rfl)
       (Nat.le_of_dvd (selected n).1 hv)⟩

lemma free_multiple (n p : ℕ) (hp : 0 < p) :
    ∃ d, 1 ≤ d ∧ d ≤ n+3 ∧ p*d ∉ terms n := by
  by_contra! h
  have sub : (Finset.Icc 1 (n+3)).image (fun i => p*i) ⊆ (terms n).toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he),terms_length] at hc
  simp at hc

/-- Pick a prime shared with the larger of the two preceding terms, and
record the preceding index. Every smaller multiple of that prime was used. -/
lemma generators : ∃ g b : ℕ → ℕ, ∀ i, 3 ≤ i →
    i-2 ≤ b i ∧ b i < i ∧ (g i).Prime ∧ g i ∣ a (b i) ∧ g i ∣ a i ∧
    (∀ r, r.Prime → r ∣ a (b i) → a i ≤ r*i) ∧
    (∀ x, 0 < x → g i ∣ x → x < a i → ∃ j, 1 ≤ j ∧ j < i ∧ a j=x) := by
  classical
  have each (i : ℕ) : ∃ q j, 3 ≤ i →
      i-2 ≤ j ∧ j < i ∧ q.Prime ∧ q ∣ a j ∧ q ∣ a i ∧
      (∀ r, r.Prime → r ∣ a j → a i ≤ r*i) ∧
      (∀ x, 0 < x → q ∣ x → x < a i → ∃ k, 1 ≤ k ∧ k < i ∧ a k=x) := by
    by_cases hi : 3 ≤ i
    · obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
      obtain ⟨q,hq,hc,hv,_⟩ := shared n
      obtain ⟨j,hj,hj',he⟩ : ∃ j, n+1 ≤ j ∧ j < n+3 ∧ a j=(max (a (n+2)) (a (n+1))) := by
        rcases max_choice (a (n+2)) (a (n+1)) with h|h
        · exact ⟨n+2,by omega,by omega,h.symm⟩
        · exact ⟨n+1,by omega,by omega,h.symm⟩
      refine ⟨q,j,fun _ => ⟨by omega,hj',hq,he ▸ hc,hv,?_,?_⟩⟩
      · intro r hr hd
        obtain ⟨d,hd₁,hd₂,free⟩ := free_multiple n r hr.pos
        exact (candidate hr (Nat.mul_pos hr.pos hd₁) free (he ▸ hd) (dvd_mul_right r d)).trans
          (Nat.mul_le_mul_left r hd₂)
      · intro x hx hd small
        have used : x ∈ terms n := by
          by_contra free
          exact small.not_ge (candidate hq hx free hc hd)
        obtain ⟨k,hk,hb,he'⟩ := (mem_terms _ _).mp used
        exact ⟨k,hk,by omega,he'⟩
    · exact ⟨2,0,fun h => (hi h).elim⟩
  choose g b h using each
  exact ⟨g,b,h⟩

/-- Every prime divisor of the ith positive term is at most i. -/
lemma factor_le_index {i p : ℕ} (hi : 1 ≤ i) (hp : p.Prime) (hd : p ∣ a i) : p ≤ i := by
  obtain ⟨g,b,data⟩ := generators
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    by_cases low : i < 3
    · obtain rfl|rfl : i=1 ∨ i=2 := by omega
      · rw [a_one] at hd
        exact (hp.not_dvd_one hd).elim
      · rw [a_two] at hd
        exact Nat.le_of_dvd (by decide) hd
    obtain ⟨left,before,hq,hqc,hqv,bound,_⟩ := data i (by omega)
    by_cases eq : p = g i
    · exact (ih (b i) before (by omega) hp (eq ▸ hqc)).trans before.le
    · have prod := ((Nat.coprime_primes hp hq).mpr eq).mul_dvd_of_dvd_of_dvd hd hqv
      have lb := Nat.le_of_dvd (a_pos i hi) prod
      have ub := bound (g i) hq hqc
      apply Nat.le_of_mul_le_mul_right (a:=p) (b:=i) (c:=g i) _ hq.pos
      simpa [Nat.mul_comm] using lb.trans ub

/-- A set of primes with a substantial reciprocal sum cannot have all its
small multiples inside a set much smaller than the interval. -/
lemma sieve_capacity {S U : Finset ℕ} {X N : ℕ} (hn : 0 < N)
    (prime : ∀ r ∈ S, r.Prime) (cards : S.card ≤ N) (cardu : U.card ≤ N)
    (contains : ∀ r ∈ S, ∀ x ∈ Ioc 0 X, r ∣ x → x ∈ U)
    (large : 256*N ≤ X) (mass : (1:ℝ)/16 ≤ ∑ r ∈ S, (1:ℝ)/r) : False := by
  classical
  let I := Ioc 0 X
  let V := I ∩ U
  let b (r x : ℕ) : ℝ := if r ∣ x then 1 else 0
  let w (x : ℕ) := ∑ r ∈ S, b r x
  let σ := ∑ r ∈ S, (1:ℝ)/r
  have nn : (0:ℝ) < N := by exact_mod_cast hn
  have big : (256:ℝ)*N ≤ X := by exact_mod_cast large
  have xPos : (0:ℝ) < X := by linarith
  have sig : (1:ℝ)/16 ≤ σ := mass
  have total (r : ℕ) : ∑ x ∈ I, b r x = ((X/r : ℕ) : ℝ) := by
    simp only [b,I,sum_boole,Nat.Ioc_filter_dvd_card_eq_div]
  have wsp (x : ℕ) (hx : x ∈ I) (hout : x ∉ V) : w x=0 := by
    apply sum_eq_zero
    intro r hr
    have h : ¬ r ∣ x := fun hd => hout (mem_inter.mpr ⟨hx,contains r hr x hx hd⟩)
    simp [b,h]
  let A := ∑ x ∈ I, w x
  let Q := ∑ x ∈ I, (w x)^2
  have sumA : ∑ x ∈ V, w x = A :=
    sum_subset (inter_subset_left (s₁:=I) (s₂:=U)) (fun x hx hv => wsp x hx hv)
  have sumQ : ∑ x ∈ V, (w x)^2 = Q :=
    sum_subset (inter_subset_left (s₁:=I) (s₂:=U)) (fun x hx hv => by simp [wsp x hx hv])
  have cardV : (V.card:ℝ) ≤ N := by
    exact_mod_cast (card_le_card (inter_subset_right (s₁:=I) (s₂:=U))).trans cardu
  have Qpos : 0 ≤ Q := sum_nonneg (fun x _ => sq_nonneg (w x))
  have cs : A^2 ≤ N*Q := by
    have h := sq_sum_le_card_mul_sum_sq (s:=V) (f:=w)
    rw [sumA,sumQ] at h
    exact h.trans (mul_le_mul_of_nonneg_right cardV Qpos)
  have low : X*σ ≤ A + N := by
    have floorL (r : ℕ) (hr : r ∈ S) :
        (X:ℝ)*(1/(r:ℝ)) ≤ ((X/r:ℕ):ℝ)+1 := by
      have rp : (0:ℝ) < r := by exact_mod_cast (prime r hr).pos
      rw [mul_one_div,div_le_iff₀ rp]
      have h := Nat.lt_mul_div_succ X (prime r hr).pos
      rw [mul_comm] at h
      exact_mod_cast h.le
    have h := sum_le_sum (s:=S) (fun r hr => floorL r hr)
    rw [←mul_sum,sum_add_distrib] at h
    have ac : A=∑ r ∈ S, ((X/r:ℕ):ℝ) := by
      dsimp only [A,w]
      rw [sum_comm]
      exact sum_congr rfl (fun r _ => total r)
    rw [←ac] at h
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    change (X:ℝ)*σ ≤ A+S.card at h
    have c : (S.card:ℝ) ≤ N := by exact_mod_cast cards
    linarith
  have pair (r s : ℕ) (hr : r ∈ S) (hs : s ∈ S) :
      (∑ x ∈ I, b r x*b s x) ≤
        (if r=s then (X:ℝ)*(1/r) else 0) + (X:ℝ)*((1/r)*(1/s)) := by
    by_cases he : r=s
    · subst s
      have idem (x : ℕ) : b r x*b r x=b r x := by by_cases h : r∣x <;> simp [b,h]
      simp_rw [idem]
      rw [total]
      simp only [if_true, mul_one_div]
      have e : ((X/r:ℕ):ℝ) ≤ X/(r:ℝ) := Nat.cast_div_le
      exact e.trans (le_add_of_nonneg_right (by positivity))
    · have cop := (Nat.coprime_primes (prime r hr) (prime s hs)).mpr he
      have cross (x : ℕ) : b r x*b s x=b (r*s) x := by
        by_cases h : r∣x ∧ s∣x
        · simp [b,h.1,h.2,cop.mul_dvd_of_dvd_of_dvd h.1 h.2]
        · have ne : ¬ r*s∣x := fun hh => h ⟨(dvd_mul_right _ _).trans hh,(dvd_mul_left _ _).trans hh⟩
          rcases not_and_or.mp h with h|h <;> simp [b,h,ne]
      simp_rw [cross]
      rw [total,if_neg he,zero_add]
      have upper : ((X/(r*s):ℕ):ℝ) ≤ X/((r*s:ℕ):ℝ) := Nat.cast_div_le
      push_cast at upper
      convert upper using 1; ring
  have highQ : Q ≤ X*σ+X*σ^2 := by
    have expansion : Q=∑ r ∈ S, ∑ s ∈ S, ∑ x ∈ I, b r x*b s x := by
      dsimp only [Q,w]
      simp_rw [sq,Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [expansion]
    apply le_trans (sum_le_sum (fun r hr => sum_le_sum (fun s hs => pair r s hr hs)))
    simp_rw [sum_add_distrib]
    have diag : (∑ r ∈ S, ∑ s ∈ S, if r=s then (X:ℝ)*(1/r) else 0)=X*σ := by
      rw [show (X:ℝ)*σ=∑ r ∈ S, (X:ℝ)*(1/r) by exact mul_sum _ _ _]
      exact sum_congr rfl (fun r hr => by simp [hr])
    rw [diag]
    apply le_of_eq
    congr 1
    dsimp only [σ]
    simp_rw [←mul_assoc (X:ℝ),←mul_sum,←sum_mul,←mul_sum]
    ring
  have sa : 0 ≤ A := by
    dsimp only [A,w]
    apply sum_nonneg
    intro x hx
    apply sum_nonneg
    intro r hr
    dsimp [b]
    split <;> norm_num
  have sx : 0 < (X:ℝ)*σ := mul_pos xPos (by linarith)
  have scale : (N:ℝ) ≤ X*σ/2 := by
    have h := mul_le_mul_of_nonneg_left sig xPos.le
    nlinarith only [h,big,nn]
  have comparison : (X:ℝ)*σ ≤ 2*A := by linarith
  have squared := pow_le_pow_left₀ sx.le comparison 2
  have ub := mul_le_mul_of_nonneg_left highQ nn.le
  have inequality : ((X:ℝ)*σ)*(X*σ) ≤ ((X:ℝ)*σ)*(4*N*(1+σ)) := by
    nlinarith only [squared,cs,ub]
  have cancel := (mul_le_mul_iff_right₀ sx).mp inequality
  have bigσ := mul_le_mul_of_nonneg_right big (show 0≤σ by linarith)
  have hj : (N:ℝ)*(256*σ) ≤ N*(4*(1+σ)) := by nlinarith only [bigσ,cancel]
  have := (mul_le_mul_iff_right₀ nn).mp hj
  linarith

lemma clean_window {L l : ℕ} (hi : l < 12*(L+1)) :
    ((Ico (6*L) l).filter (fun d => ¬ 2∣d ∧ ¬ 3∣d)).card ≤ 2*(L+2) := by
  let B := Icc L (2*L+1)
  have cover : (Ico (6*L) l).filter (fun d => ¬ 2∣d ∧ ¬ 3∣d) ⊆
      B.image (fun k => 6*k+1) ∪ B.image (fun k => 6*k+5) := by
    intro d hd
    obtain ⟨hm,h2,h3⟩ := mem_filter.mp hd
    obtain ⟨lo,up⟩ := mem_Ico.mp hm
    have hB : d/6 ∈ B := mem_Icc.mpr (by constructor <;> omega)
    have rem : d%6=1 ∨ d%6=5 := by omega
    rcases rem with h|h
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨d/6,hB,by omega⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨d/6,hB,by omega⟩))
  have hb : B.card=L+2 := by dsimp [B]; rw [Nat.card_Icc]; omega
  have hh := (card_le_card cover).trans (card_union_le _ _)
  have h₁ := card_image_le (s:=B) (f:=fun k => 6*k+1)
  have h₂ := card_image_le (s:=B) (f:=fun k => 6*k+5)
  omega

lemma mass_of_cover {l L : ℕ} {G S : Finset ℕ}
    (lo : 0<L) (factor : l ≤ 16*L) (many : L ≤ G.card)
    (covered : ∀ d ∈ G, 0<d ∧ d≤l ∧ ∃ r ∈ S, r∣d) :
    (1:ℝ)/16 ≤ ∑ r ∈ S, (1:ℝ)/r := by
  classical
  have sub : G ⊆ S.biUnion (fun r => (Ioc 0 l).filter (r∣·)) := by
    intro d hd
    obtain ⟨h₁,h₂,r,hr,hdiv⟩ := covered d hd
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,hdiv⟩⟩
  have hc := (many.trans (card_le_card sub)).trans card_biUnion_le
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hr : (L:ℝ) ≤ ∑ r ∈ S, ((l/r:ℕ):ℝ) := by exact_mod_cast hc
  have hh := sum_le_sum (s:=S) (fun r _ => (Nat.cast_div_le (m:=l) (n:=r) :
    ((l/r:ℕ):ℝ) ≤ (l:ℝ)/r))
  have form : (∑ r ∈ S, (l:ℝ)/r)=l*(∑ r ∈ S, (1:ℝ)/r) := by
    rw [mul_sum]
    simp only [mul_one_div]
  rw [form] at hh
  have lpos : 0 < (L:ℝ) := by exact_mod_cast lo
  have h16 : (l:ℝ) ≤ 16*L := by exact_mod_cast factor
  have nonneg : 0 ≤ ∑ r ∈ S, (1:ℝ)/r := sum_nonneg (fun _ _ => by positivity)
  have both := (hr.trans hh).trans (mul_le_mul_of_nonneg_right h16 nonneg)
  have div : (L:ℝ)*1 ≤ (L:ℝ)*(16*(∑ r ∈ S, (1:ℝ)/r)) := by nlinarith only [both]
  have := (mul_le_mul_iff_right₀ lpos).mp div
  linarith

lemma two_children {P C : Finset ℕ} {t : ℕ → ℕ} {t₀ : ℕ}
    (inj : Set.InjOn t P)
    (cover : ∀ d ∈ P, t d=t₀ ∨ t d=t₀+1 ∨ ∃ e ∈ C, t d=t e+1 ∨ t d=t e+2) :
    P.card ≤ 2+2*C.card := by
  classical
  let A := C.image (fun e => t e+1)
  let B := C.image (fun e => t e+2)
  have sub : P.image t ⊆ ({t₀,t₀+1} : Finset ℕ) ∪ (A ∪ B) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rcases cover d hd with h|h|⟨e,he,h|h⟩
    · exact mem_union_left _ (by simp [h])
    · exact mem_union_left _ (by simp [h])
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨e,he,h.symm⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨e,he,h.symm⟩))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_iff.mpr inj] at h
  have h₁ : A.card≤C.card := card_image_le
  have h₂ : B.card≤C.card := card_image_le
  have h₃ := card_union_le A B
  have h₄ : ({t₀,t₀+1}:Finset ℕ).card≤2 := by simp
  omega

lemma window_entries {N p l L : ℕ} {g b t : ℕ → ℕ} (pp : p.Prime) (_hn : 3 ≤ N)
    (recBound : ∀ i < N, a i < p*l)
    (high : 256*N < p*(6*L)) (hL : 100 ≤ L) (tail : l < 12*(L+1)) (base : 12*L ≤ l)
    (idx : ∀ d ∈ Ico (6*L) l, 3 ≤ t d ∧ t d<N ∧ a (t d)=p*d)
    (data : ∀ i, 3 ≤ i →
      i-2 ≤ b i ∧ b i < i ∧ (g i).Prime ∧ g i ∣ a (b i) ∧ g i ∣ a i ∧
      (∀ r, r.Prime → r ∣ a (b i) → a i ≤ r*i) ∧
      (∀ x, 0 < x → g i ∣ x → x < a i → ∃ j, 1 ≤ j ∧ j < i ∧ a j=x)) :
    L ≤ ((Ico (6*L) l).filter (fun d => g (t d) ≠ p)).card := by
  classical
  let D := Ico (6*L) l
  let P := D.filter (fun d => g (t d)=p)
  let C := D.filter (fun d => ¬ 2∣d ∧ ¬ 3∣d)
  have clean : C.card ≤ 2*(L+2) := clean_window tail
  have dinj : Set.InjOn t D := by
    intro d hd e he eq
    exact Nat.eq_of_mul_eq_mul_left pp.pos
      (((idx _ hd).2.2.symm.trans (congrArg a eq)).trans (idx _ he).2.2)
  have dlarge {d : ℕ} (hd : d ∈ D) : 256*N < a (t d) := by
    rw [(idx _ hd).2.2]
    exact high.trans_le (Nat.mul_le_mul_left p (mem_Ico.mp hd).1)
  have hP : P.card ≤ 2+2*C.card := by
    by_cases non : P.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp non]
    obtain ⟨d₀,h₀,least⟩ := exists_min_image P t non
    have h₀D := (mem_filter.mp h₀).1
    have g₀ := (mem_filter.mp h₀).2
    have old := (data (t d₀) (idx _ h₀D).1).2.2.2.2.2.2
    apply two_children (t₀:=t d₀) (dinj.mono (filter_subset _ _))
    intro d hd
    obtain ⟨hD,hdp⟩ := mem_filter.mp hd
    have low := least d hd
    by_cases early : t d < t d₀+2
    · omega
    right; right
    let j := b (t d)
    obtain ⟨before,after,_,divides,_,small,_⟩ := data (t d) (idx _ hD).1
    change t d-2 ≤ j at before
    change j < t d at after
    have pd : p ∣ a j := hdp ▸ divides
    obtain ⟨e,he⟩ := pd
    have jN := after.trans (idx _ hD).2.1
    have jpos : 1 ≤ j := by have := (idx _ hD).1; omega
    have eD : e ∈ D := by
      apply mem_Ico.mpr
      constructor
      · by_contra! below
        have es : a j < a (t d₀) := by
          rw [he,(idx _ h₀D).2.2]
          exact Nat.mul_lt_mul_of_pos_left (below.trans_le (mem_Ico.mp h₀D).1) pp.pos
        obtain ⟨k,_,klt,ke⟩ := old (a j) (a_pos _ jpos) (g₀ ▸ (show p ∣ a j from ⟨e,he⟩)) es
        have := a_injective ke
        omega
      · have smallval := recBound j jN
        rw [he] at smallval
        exact Nat.lt_of_mul_lt_mul_left smallval
    have noSmall (r : ℕ) (hr : r.Prime) (hr₃ : r ≤ 3) : ¬ r ∣ e := by
      intro dre
      have dr : r ∣ a j := he ▸ dvd_mul_of_dvd_right dre p
      have bnd := small r hr dr
      have ub := Nat.mul_le_mul hr₃ (idx _ hD).2.1.le
      have lb := dlarge hD
      omega
    have ec : e ∈ C := mem_filter.mpr ⟨eD,noSmall 2 Nat.prime_two (by decide),
      noSmall 3 Nat.prime_three (by decide)⟩
    have posEq : t e=j := a_injective ((idx _ eD).2.2.trans he.symm)
    exact ⟨e,ec,by omega⟩
  have partition := D.card_filter_add_card_filter_not (fun d => g (t d)=p)
  change P.card + _ = D.card at partition
  have size : D.card = l-6*L := Nat.card_Ico _ _
  change L ≤ (D.filter (fun d => ¬g (t d)=p)).card
  omega

/-- An unconditional linear bound for the sequence. The argument counts
distinct generators in a window of multiples below a purported record. -/
lemma linear_growth (N : ℕ) : a N ≤ 1200*N := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_contra! bad
    have n₃ : 3 ≤ N := by
      by_contra! hsmall
      interval_cases N <;> simp [a_zero,a_one,a_two] at bad
    obtain ⟨g,b,data⟩ := generators
    obtain ⟨_,_,pp,pctrl,pdiv,small,previous⟩ := data N n₃
    let p := g N
    change p.Prime at pp
    change p ∣ a N at pdiv
    obtain ⟨l,hl⟩ := pdiv
    have pN : p ≤ N := factor_le_index (by omega) pp ⟨l,hl⟩
    have lN : l ≤ N := Nat.le_of_mul_le_mul_left
      (show p*l ≤ p*N by rw [←hl]; exact small p pp pctrl) pp.pos
    have lbig : 1200 < l := by
      by_contra! h
      have bound := Nat.mul_le_mul pN h
      rw [hl] at bad
      nlinarith only [bound,bad]
    let L := l/12
    have floor : 12*L ≤ l ∧ l < 12*(L+1) := by dsimp [L]; omega
    have largeL : 100 ≤ L := by dsimp [L]; omega
    have medium : l ≤ 24*L := by omega
    have high : 256*N < p*(6*L) := by
      have h := Nat.mul_le_mul_left p medium
      rw [hl] at bad
      nlinarith only [bad,h]
    have recBound (i : ℕ) (hi : i<N) : a i < p*l := by
      have u := ih i hi
      rw [←hl]
      omega
    let D := Ico (6*L) l
    have times (d : ℕ) : ∃ j, d ∈ D → 3 ≤ j ∧ j<N ∧ a j=p*d := by
      by_cases h : d ∈ D
      · obtain ⟨lo,up⟩ := mem_Ico.mp h
        have less : p*d < a N := hl ▸ Nat.mul_lt_mul_of_pos_left up pp.pos
        have pos := Nat.mul_pos pp.pos (show 0<d by omega)
        obtain ⟨j,hj,hj',eq⟩ := previous (p*d) pos (dvd_mul_right p d) less
        have far := high.trans_le (Nat.mul_le_mul_left p lo)
        have h₃ : 3 ≤ j := by
          by_contra! jsmall
          obtain rfl|rfl : j=1 ∨ j=2 := by omega
          · rw [a_one] at eq; omega
          · rw [a_two] at eq; omega
        exact ⟨j,fun _ => ⟨h₃,hj',eq⟩⟩
      · exact ⟨0,fun hd => (h hd).elim⟩
    choose t idx using times
    let G := D.filter (fun d => g (t d) ≠ p)
    let S := G.image (fun d => g (t d))
    have many : L ≤ G.card := window_entries pp n₃ recBound high largeL floor.2 floor.1 idx data
    have primeS (r : ℕ) (hr : r ∈ S) : r.Prime := by
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
      exact (data _ (idx _ (mem_filter.mp hd).1).1).2.2.1
    have get (d : ℕ) (hd : d ∈ G) :
        0<d ∧ d≤l ∧ ∃ r ∈ S, r∣d := by
      obtain ⟨hdD,ne⟩ := mem_filter.mp hd
      obtain ⟨lo,up⟩ := mem_Ico.mp hdD
      obtain ⟨_,_,hr,_,rv,_,_⟩ := data _ (idx _ hdD).1
      rw [(idx _ hdD).2.2] at rv
      have nd : ¬ g (t d) ∣ p := hr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hr pp).mpr ne)
      exact ⟨by omega,up.le,g (t d),mem_image_of_mem _ hd,(hr.dvd_mul.mp rv).resolve_left nd⟩
    have mass := mass_of_cover (by omega : 0<L) (by omega : l≤16*L) many get
    let U := (Icc 1 N).image a
    have Ucard : U.card ≤ N := (card_image_le).trans (by rw [Nat.card_Icc]; omega)
    have Scard : S.card ≤ N := by
      have h₁ : S.card ≤ G.card := card_image_le
      have h₂ : G.card ≤ D.card := card_le_card (filter_subset _ _)
      have h₃ : D.card=l-6*L := Nat.card_Ico _ _
      omega
    apply sieve_capacity (X:=256*N) (N:=N) (U:=U) (by omega) primeS Scard Ucard _ le_rfl mass
    intro r hr x hx div
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    have dD := (mem_filter.mp hd).1
    obtain ⟨xpos,xb⟩ := mem_Ioc.mp hx
    have lo := (mem_Ico.mp dD).1
    have lb := high.trans_le (Nat.mul_le_mul_left p lo)
    rw [←(idx _ dD).2.2] at lb
    obtain ⟨k,kpos,kb,eq⟩ := (data _ (idx _ dD).1).2.2.2.2.2.2 x xpos div (xb.trans_lt lb)
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨kpos,(kb.trans (idx _ dD).2.1).le⟩,eq⟩

lemma disjoint_maxima : Function.Injective (fun j => (max (a (2*j+2)) (a (2*j+1)))) := by
  intro j k he
  rcases max_choice (a (2*j+2)) (a (2*j+1)) with hj|hj <;>
    rcases max_choice (a (2*k+2)) (a (2*k+1)) with hk|hk <;>
    change max _ _ = max _ _ at he <;> rw [hj,hk] at he <;>
    have h := a_injective he <;> omega

/-- The harmonic mass of any finite family of numbers eventually coprime
to every maximum is bounded uniformly, independently of that family. -/
lemma avoided_reciprocal (D : Finset ℕ) (pos : ∀ d ∈ D, 0<d)
    (avoid : ∀ d ∈ D, ∃ N, ∀ k ≥ N, ((max (a (k+2)) (a (k+1)))).Coprime d) :
    ∑ d ∈ D, (1:ℝ)/d ≤ 2400 := by
  classical
  let c := fun k => (max (a (2*k+2)) (a (2*k+1)))
  have bound (k : ℕ) : c k ≤ 2400*(k+1) := max_le
    ((linear_growth _).trans (by omega)) ((linear_growth _).trans (by omega))
  choose! start good using avoid
  let N := D.sup start
  let L := D.prod id
  have hL : 0<L := prod_pos (fun d hd => pos d hd)
  have divL {d : ℕ} (hd : d ∈ D) : d ∣ L := dvd_prod_of_mem id hd
  have cop (j : ℕ) : (c (N+j)).Coprime L := Nat.Coprime.prod_right (fun d hd =>
    good d hd _ (by have : start d ≤ N := le_sup hd; omega))
  have scaled : (∑ d ∈ D, L/d) ≤ 2400*L := by
    let T := 2400*N*L+2
    let f := fun d j : ℕ => c (N+j)*d
    let block := fun d : ℕ => (range (T*(L/d))).image (f d)
    have unique {d : ℕ} (hd : d ∈ D) : Function.Injective (f d) := by
      intro a b he
      exact Nat.add_left_cancel (disjoint_maxima (Nat.eq_of_mul_eq_mul_right (pos d hd) he))
    have recover {d : ℕ} (hd : d ∈ D) (j : ℕ) : (f d j).gcd L = d :=
      Nat.gcd_mul_of_coprime_of_dvd (cop j) (divL hd)
    have disj : (D : Set ℕ).PairwiseDisjoint block := by
      intro d hd e he hne
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,hj⟩ := mem_image.mp hx
      obtain ⟨k,_,hk⟩ := mem_image.mp hy
      exact hne ((recover hd j).symm.trans ((congrArg (fun n : ℕ => n.gcd L)
        (hj.trans hk.symm)).trans (recover he k)))
    have sub : D.biUnion block ⊆ range (2400*(N*L+T*L)+1) := by
      apply biUnion_subset.mpr
      intro d hd x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      apply mem_range.mpr
      have low := mem_range.mp hj
      have h₁ := Nat.mul_le_mul_right d (bound (N+j))
      have h₂ := Nat.mul_le_mul_right d (show j+1 ≤ T*(L/d) by omega)
      have h₃ := Nat.mul_le_mul_left N (Nat.le_of_dvd hL (divL hd))
      have h₄ : T*(L/d)*d=T*L := by rw [Nat.mul_assoc,Nat.div_mul_cancel (divL hd)]
      change c (N+j)*d < 2400*(N*L+T*L)+1
      nlinarith only [h₁,h₂,h₃,h₄]
    have hc := card_le_card sub
    rw [card_biUnion disj,card_range] at hc
    have block_card {d : ℕ} (hd : d ∈ D) : (block d).card = T*(L/d) := by
      simp only [block,card_image_of_injective _ (unique hd),card_range]
    rw [sum_congr rfl (fun d hd => block_card hd),←mul_sum] at hc
    by_contra! gt
    have hh := Nat.mul_le_mul_left T (show 2400*L+1 ≤ ∑ d ∈ D, L/d by omega)
    dsimp only [T] at hh hc
    nlinarith only [hh,hc]
  have cast_bound : (∑ d ∈ D, ((L/d : ℕ):ℝ)) ≤ 2400*(L:ℝ) := by exact_mod_cast scaled
  have hmul : (L:ℝ)*(∑ d ∈ D,(1:ℝ)/d)=∑ d ∈ D,((L/d : ℕ):ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [Nat.cast_div (divL hd) (by exact_mod_cast (pos d hd).ne')]
    ring
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  nlinarith only [hmul,cast_bound,hp]

lemma missing_reciprocal_bound (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ i, 1 ≤ i → a i ≠ d) : ∑ d ∈ D, (1:ℝ)/d ≤ 2400 := by
  apply avoided_reciprocal D pos
  intro d hd
  obtain ⟨N,escape⟩ := a_large d
  refine ⟨N,fun k hk => Nat.coprime_of_dvd (fun q hq qc qd => ?_)⟩
  have free : d ∉ terms k := by
    intro used
    obtain ⟨j,hj,_,eq⟩ := (mem_terms k d).mp used
    exact miss d hd j hj eq
  exact (escape (k+3) (by omega)).not_ge (candidate hq (pos d hd) free qc qd)

/-- The number of omitted positive integers up to x is o(x). The finite-set
formulation applies to any selection of missing numbers in the interval. -/
lemma omissions_density_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ≥ N, ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d ≤ x ∧ ∀ i, 1 ≤ i → a i ≠ d) → (D.card : ℝ) < ε*x := by
  classical
  let S := fun d : ℕ => 0 < d ∧ ∀ i, 1 ≤ i → a i ≠ d
  let f := fun d : ℕ => if S d then (1 : ℝ)/d else 0
  have fpos (d : ℕ) : 0 ≤ f d := by dsimp [f]; split <;> positivity
  have total : Summable f := by
    apply summable_of_sum_le (c:=2400) fpos
    intro D
    have pos (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.1
    have miss (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.2
    simpa only [f,Finset.sum_filter] using missing_reciprocal_bound (D.filter S) pos miss
  obtain ⟨K,hK⟩ := summable_iff_vanishing_norm.mp total (ε/2) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K.card:ℝ)/ε)
  refine ⟨N,fun x hx D hD => ?_⟩
  let E := D \ K
  have es (d) (hd : d ∈ E) := hD d (Finset.mem_sdiff.mp hd).1
  have small := hK E Finset.sdiff_disjoint
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun d _ => fpos d))] at small
  have ne : (E.card:ℝ) ≤ x*(∑ d ∈ E, f d) := by
    rw [Finset.mul_sum]
    calc
      (E.card:ℝ) = ∑ _d ∈ E, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun d hd => by
        have h := es d hd
        have ps : S d := ⟨h.1,h.2.2⟩
        simp only [f,if_pos ps,one_div,← div_eq_mul_inv]
        apply (one_le_div (by exact_mod_cast h.1 : (0:ℝ)<d)).mpr
        exact_mod_cast h.2.1)
  have splitcard : (D.card:ℝ) ≤ E.card+(K.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=D) (t:=K))
  have far : 2*(K.card:ℝ) < ε*x := by
    have h := (div_lt_iff₀ hε).mp hN
    have t : (N:ℝ) ≤ x := by exact_mod_cast hx
    nlinarith only [h,mul_le_mul_of_nonneg_right t hε.le]
  have hx0 : (0:ℝ) ≤ x := by positivity
  nlinarith only [ne,splitcard,far,mul_le_mul_of_nonneg_left small.le hx0]

/-- Even the primes dividing arbitrarily late maxima have divergent
reciprocal sum. Every positive multiple of each such prime occurs. -/
lemma abundant_controllers (M : ℝ) : ∃ D : Finset ℕ,
    (∀ p ∈ D, p.Prime ∧ ∀ N, ∃ k ≥ N, p ∣ (max (a (k+2)) (a (k+1)))) ∧ M < ∑ p ∈ D,(1:ℝ)/p := by
  classical
  by_contra! bounded
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c:=M+2400)
  · intro n
    simp only [Set.indicator_apply]
    split <;> positivity
  intro T
  let P := T.filter Nat.Prime
  let recurs := fun p : ℕ => ∀ N : ℕ, ∃ k ≥ N, p ∣ (max (a (k+2)) (a (k+1)))
  let R := P.filter recurs
  let E := P.filter (fun p => ¬recurs p)
  have hr := bounded R (fun p hp => by
    obtain ⟨hP,good⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hP).2,good⟩)
  have he : ∑ p ∈ E,(1:ℝ)/p ≤ 2400 := by
    apply avoided_reciprocal E (fun p hp => ((mem_filter.mp (mem_filter.mp hp).1).2).pos)
    intro p hp
    obtain ⟨hP,hnot⟩ := mem_filter.mp hp
    have pr := (mem_filter.mp hP).2
    change ¬ ∀ N : ℕ, ∃ k ≥ N, p ∣ (max (a (k+2)) (a (k+1))) at hnot
    push Not at hnot
    obtain ⟨N,hN⟩ := hnot
    exact ⟨N,fun k hk => (pr.coprime_iff_not_dvd.mpr (hN k hk)).symm⟩
  have split := P.sum_filter_add_sum_filter_not recurs (fun p : ℕ => (1:ℝ)/p)
  change (∑ p ∈ R,(1:ℝ)/p)+(∑ p ∈ E,(1:ℝ)/p)=∑ p ∈ P,(1:ℝ)/p at split
  have same : (∑ p ∈ T, {q:ℕ | q.Prime}.indicator (fun n : ℕ => (1:ℝ)/n) p)=
      ∑ p ∈ P, (1:ℝ)/p := by
    simp only [P,Finset.sum_filter,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [same]
  linarith

lemma prime_prefix_mass (M : ℝ) : ∃ K : ℕ,
    M < ∑ n ∈ (range K).filter (fun i => (a i).Prime), (1:ℝ)/a n := by
  classical
  obtain ⟨D,good,rich⟩ := abundant_controllers M
  have occurs (p : ℕ) (hp : p ∈ D) : ∃ i, a i=p := by
    obtain ⟨pr,again⟩ := good p hp
    have c (N : ℕ) : ∃ j ≥ N, p ∣ max (a j) (a (j+1)) := by
      obtain ⟨k,hk,hd⟩ := again N
      exact ⟨k+1,by omega,by simpa only [max_comm] using hd⟩
    obtain ⟨i,_,hev⟩ := all_multiples p pr c 1 (by decide)
    exact ⟨i,by simpa using hev⟩
  choose! index atIndex using occurs
  let K := D.sup index+1
  let P := (range K).filter (fun i => (a i).Prime)
  have included : D.image index ⊆ P := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hp)),by rw [atIndex p hp]; exact (good p hp).1⟩
  have inj : Set.InjOn index D := by
    intro p hp q hq e
    exact (atIndex p hp).symm.trans ((congrArg a e).trans (atIndex q hq))
  have equal_sum : (∑ i ∈ D.image index, (1:ℝ)/a i)=∑ p ∈ D,(1:ℝ)/p := by
    rw [sum_image inj]
    exact sum_congr rfl (fun p hp => by rw [atIndex p hp])
  have larger := sum_le_sum_of_subset_of_nonneg (f:=fun i => (1:ℝ)/a i) included
    (fun _ _ _ => by positivity)
  rw [equal_sum] at larger
  exact ⟨K,rich.trans_le larger⟩

/-- Two greedy choices from the same reference are in strictly increasing order. -/
lemma rising_same {n : ℕ} (he : (max (a (n+2)) (a (n+1))) = (max (a (n+3)) (a (n+2)))) : a (n+3) < a (n+4) := by
  have h : a (n+4) ∉ terms n := by
    intro hx
    obtain ⟨i,hi,hb,hi'⟩ := (mem_terms _ _).mp hx
    exact a_ne i (n+4) hi (by omega) hi'
  have hg := (selected (n+1)).2.2
  change 1 < (a (n+4)).gcd ((max (a (n+3)) (a (n+2)))) at hg
  rw [← he] at hg
  exact lt_of_le_of_ne ((spec_aux n (two_le_max n)).2.2.2 _ (a_pos _ (by omega)) h hg)
    (a_ne (n+3) (n+4) (by omega) (by omega))

/-- The max rule never makes two consecutive descents. This argument was
suggested in the A352976 project note by 7fff-zip. -/
lemma rebound (n : ℕ) : a (n+2) < a (n+1) → a (n+2) < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_one]
  | succ n ih =>
    intro h
    change a (n+3) < a (n+2) at h
    have before : a (n+1) ≤ a (n+2) := by
      by_contra! ht
      exact h.not_gt (ih ht)
    apply rising_same
    rw [max_eq_left before,max_eq_right h.le]

lemma later_fresh {i n : ℕ} (hi : n+2 < i) : a i ∉ terms n := by
  intro hx
  obtain ⟨j,hj,hb,he⟩ := (mem_terms _ _).mp hx
  exact a_ne j i hj (by omega) he

lemma small_factor {p x : ℕ} (_hp : p.Prime) (hd : p ∣ x) (hpos : 0 < x) (hne : x ≠ p) :
    2*p ≤ x := by
  obtain ⟨k,rfl⟩ := hd
  have hh : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> simp_all
  simpa [two_mul,mul_comm] using Nat.mul_le_mul_left p hh

/-- Choosing a prime that has just risen above its predecessor makes an even
maximum unless its double was already present. -/
lemma rising_prime {n p : ℕ} (hp : p.Prime) (he : a (n+3)=p)
    (rise : a (n+2) ≤ p) (fresh : 2*p ∉ terms (n+1)) : a (n+4)=2*p := by
  have hc : (max (a (n+3)) (a (n+2)))=p := by
    rw [he,max_eq_left rise]
  have upper := candidate (n:=n+1) hp (show 0 < 2*p by have := hp.pos; omega) fresh
    (show p ∣ (max (a (n+3)) (a (n+2))) by rw [hc]) (dvd_mul_left p 2)
  obtain ⟨q,hq,hd,hv,_⟩ := shared (n+1)
  rw [hc] at hd
  rcases (Nat.dvd_prime hp).mp hd with hbad|hqp
  · exact (hq.ne_one hbad).elim
  · subst q
    exact le_antisymm upper (small_factor hp hv (a_pos _ (by omega)) (fun ht =>
      a_ne (n+3) (n+4) (by omega) (by omega) (he.trans ht.symm)))

/-- If an odd control contains three distinct prime factors, two of which are
different from p, then its cofactor at p is at least 3*5. -/
lemma triple_size {p q r x : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hx : 0 < x) (odd : ¬ 2 ∣ x) (pd : p ∣ x) (qd : q ∣ x) (rd : r ∣ x)
    (qp : q ≠ p) (rp : r ≠ p) (rq : r ≠ q) : 15*p ≤ x := by
  have q2 : q ≠ 2 := fun h => odd (h ▸ qd)
  have r2 : r ≠ 2 := fun h => odd (h ▸ rd)
  have qo := hq.eq_two_or_odd.resolve_left q2
  have ro := hr.eq_two_or_odd.resolve_left r2
  have qthree : 3 ≤ q := by have := hq.two_le; omega
  have rthree : 3 ≤ r := by have := hr.two_le; omega
  have prod : 15 ≤ q*r := by
    rcases lt_or_gt_of_ne rq with h|h
    · exact Nat.mul_le_mul (show 5 ≤ q by omega) rthree
    · exact Nat.mul_le_mul qthree (show 5 ≤ r by omega)
  obtain ⟨k,hk⟩ := pd
  have qk : q ∣ k := (hq.dvd_mul.mp (hk ▸ qd)).resolve_left
    (hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr qp))
  have rk : r ∣ k := (hr.dvd_mul.mp (hk ▸ rd)).resolve_left
    (hr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hr hp).mpr rp))
  have qr := ((Nat.coprime_primes hq hr).mpr rq.symm).mul_dvd_of_dvd_of_dvd qk rk
  have pos : 0 < k := by by_contra! hk0; simp_all
  rw [hk,mul_comm p k]
  exact Nat.mul_le_mul_right p (prod.trans (Nat.le_of_dvd pos qr))

/-- If the double of a prime is still unused when the prime appears, an
adjacent maximum is even or the preceding term is at least fifteen times the prime. -/
lemma prime_neighborhood {n p : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (fresh : 2*p ∉ terms (n+2)) :
    2 ∣ (max (a (n+5)) (a (n+4))) ∨ 2 ∣ (max (a (n+4)) (a (n+3))) ∨ 15*p ≤ a (n+3) := by
  have twice : 0 < 2*p := by have := hp.pos; omega
  have event (e : a (n+5)=2*p) : 2 ∣ (max (a (n+5)) (a (n+4))) := by
    change 2 ∣ max (a (n+5)) (a (n+4))
    rw [e,he,max_eq_left (by omega)]
    exact dvd_mul_right _ _
  by_cases rising : a (n+3) ≤ p
  · exact Or.inl (event (rising_prime (n:=n+1) hp he rising fresh))
  have lower : a (n+2) ≤ a (n+3) := by
    by_contra! down
    exact rising ((rebound (n+1) down).le.trans (by rw [he]))
  have c₁ : (max (a (n+3)) (a (n+2)))=a (n+3) := max_eq_left lower
  have c₂ : (max (a (n+4)) (a (n+3)))=a (n+3) := by
    change max (a (n+4)) (a (n+3))=a (n+3)
    rw [he,max_eq_right (by omega)]
  by_cases even : 2 ∣ a (n+3)
  · exact Or.inr (Or.inl (by rw [c₂]; exact even))
  obtain ⟨t,ht,htc,htv,_⟩ := shared (n+1)
  change t ∣ a (n+4) at htv
  rw [he] at htv
  have tp : t=p := ((Nat.dvd_prime hp).mp htv).resolve_left ht.ne_one
  have pd : p ∣ a (n+3) := tp ▸ c₁ ▸ htc
  have lowerC := small_factor hp pd (a_pos _ (by omega)) (by omega : a (n+3) ≠ p)
  have rise : p < a (n+5) := he ▸ rising_same (n:=n+1) (c₁.trans c₂.symm)
  have upper := candidate (n:=n+2) hp twice fresh (by rw [c₂]; exact pd) (dvd_mul_left p 2)
  change a (n+5) ≤ 2*p at upper
  by_cases hit : a (n+5)=2*p
  · exact Or.inl (event hit)
  have lt : a (n+5) < 2*p := lt_of_le_of_ne upper hit
  obtain ⟨q,hq,qc,qd,_⟩ := shared n
  obtain ⟨r,hr,rc,rd,_⟩ := shared (n+2)
  have rp : r ≠ p := by
    rintro rfl
    exact lt.not_ge (small_factor hr rd (a_pos _ (by omega)) rise.ne')
  have qp : q ≠ p := by
    rintro rfl
    have freshP : q ∉ terms n := he ▸ later_fresh (n:=n) (i:=n+4) (by omega)
    exact rising (candidate hq hq.pos freshP qc dvd_rfl)
  have rq : r ≠ q := by
    rintro rfl
    have bound := candidate hq (a_pos (n+5) (by omega))
      (later_fresh (n:=n) (i:=n+5) (by omega)) qc rd
    omega
  exact Or.inr (Or.inr (triple_size hp hq hr (a_pos _ (by omega)) even pd qd (c₂ ▸ rc) qp rp rq))

/-- If no late reference is even, a sufficiently large prime precedes its
double. Otherwise the double could only have been chosen via 2 or via the
as yet unused prime. -/
lemma no_early_double {N n p : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ k ≥ N, ¬ 2 ∣ (max (a (k+2)) (a (k+1)))) : 2*p ∉ terms (n+2) := by
  intro hh
  obtain ⟨j,hj,hb,hv⟩ := (mem_terms _ _).mp hh
  have far : N+5 ≤ j := by
    by_contra! h
    have bound := Finset.le_sup (s:=Finset.range (N+5)) (f:=a) (Finset.mem_range.mpr h)
    rw [hv] at bound
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  obtain ⟨q,hq,hqc,hqv,i,hi,hik,hiv⟩ := shared k
  rw [hv] at hqv
  rcases hq.dvd_mul.mp hqv with htwo|hprime
  · have eq := ((Nat.dvd_prime Nat.prime_two).mp htwo).resolve_left hq.ne_one
    exact odd k (by omega) (eq ▸ hqc)
  · have eq := ((Nat.dvd_prime hp).mp hprime).resolve_left hq.ne_one
    have same := a_injective ((hiv.trans eq).trans he.symm)
    have pos := hp.pos
    by_cases hj' : k+3=n+4
    · have both := (congrArg a hj').symm.trans hv
      rw [he] at both
      omega
    · omega

/-- A counterexample would force every sufficiently large prime term to drop
from a predecessor at least fifteen times as large. -/
lemma eventual_drop {N : ℕ} (odd : ∀ k ≥ N, ¬ 2 ∣ (max (a (k+2)) (a (k+1)))) :
    ∃ B, ∀ n, (a (n+4)).Prime → B < a (n+4) → 15*a (n+4) ≤ a (n+3) := by
  refine ⟨(Finset.range (N+5)).sup a,fun n hp hlarge => ?_⟩
  have far : N ≤ n := by
    by_contra! h
    exact hlarge.not_ge (Finset.le_sup (s:=Finset.range (N+5)) (f:=a) (Finset.mem_range.mpr (by omega)))
  have fresh := no_early_double hp rfl hlarge odd
  exact ((prime_neighborhood hp rfl fresh).resolve_left (odd (n+3) (by omega))).resolve_left
    (odd (n+2) (by omega))

/-- It suffices that prime terms preceded by a drop of factor strictly less
than fifteen are unbounded. -/
lemma even_controls_of_moderate_drops
    (h : ∀ B, ∃ n, (a (n+4)).Prime ∧ B < a (n+4) ∧ a (n+3) < 15*a (n+4)) :
    ∀ N, ∃ k, N ≤ k ∧ 2 ∣ (max (a (k+2)) (a (k+1))) := by
  intro N
  by_contra! odd
  obtain ⟨B,hB⟩ := eventual_drop odd
  obtain ⟨n,hp,hhigh,hd⟩ := h B
  exact hd.not_ge (hB n hp hhigh)

/-- Prime terms arriving at or beyond five times their value contribute
at most one third of the prime reciprocal mass, up to an additive constant. -/
def H1 : Prop := ∃ C : ℝ, ∀ K : ℕ,
  let P := (range K).filter (fun i => (a i).Prime)
  3*(∑ i ∈ P.filter (fun j => 5*a j ≤ j), (1:ℝ)/a i) ≤
    (∑ i ∈ P, (1:ℝ)/a i) + C

/-- Prime terms whose predecessor exceeds three times their index contribute
at most one third of the prime reciprocal mass, up to an additive constant. -/
def H2 : Prop := ∃ C : ℝ, ∀ K : ℕ,
  let P := (range K).filter (fun i => (a i).Prime)
  3*(∑ i ∈ P.filter (fun j => 3*j < a (j-1)), (1:ℝ)/a i) ≤
    (∑ i ∈ P, (1:ℝ)/a i) + C

theorem main : H1 → H2 → OMA.R_oeis_a352976_R1.H1 := by
  classical
  rintro ⟨C,late⟩ ⟨E,tall⟩ _ N
  by_contra! no
  have odd (k : ℕ) (hk : N ≤ k) : ¬ 2 ∣ (max (a (k+2)) (a (k+1))) := by
    intro div
    apply no (k+1) (by omega)
    simpa only [max_comm] using div
  obtain ⟨B,drop⟩ := eventual_drop odd
  obtain ⟨J,escape⟩ := OMA.R_oeis_a352976_R1.a_large B
  let J₀ := J+4
  obtain ⟨K,large⟩ := prime_prefix_mass (3*(J₀:ℝ)+C+E)
  let P := (range K).filter (fun i => (a i).Prime)
  let w := fun i : ℕ => (1:ℝ)/a i
  let u := fun j : ℕ => 5*a j ≤ j
  let v := fun j : ℕ => 3*j < a (j-1)
  have ub₁ : 3*(∑ i ∈ P.filter u, w i) ≤ (∑ i ∈ P,w i)+C := late K
  have ub₂ : 3*(∑ i ∈ P.filter v, w i) ≤ (∑ i ∈ P,w i)+E := tall K
  have cover (i : ℕ) (hi : i ∈ P) :
      w i ≤ (if i < J₀ then (1:ℝ) else 0) + (if u i then w i else 0) + (if v i then w i else 0) := by
    have hp := (mem_filter.mp hi).2
    have pos : 0 ≤ w i := by dsimp [w]; positivity
    by_cases before : i < J₀
    · have wt : w i ≤ 1 := (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_le)
      by_cases hu : u i <;> by_cases hv : v i <;> (simp [before,hu,hv]; try linarith)
    · obtain ⟨n,he⟩ : ∃ n, i=n+4 := ⟨i-4,by dsimp [J₀] at before; omega⟩
      have hbig := escape i (by dsimp [J₀] at before; omega)
      have fall : 15*a i ≤ a (i-1) := by
        subst i
        exact drop n hp hbig
      by_cases hu : u i
      · by_cases hv : v i <;> (simp [before,hu,hv]; try linarith)
      · have hv : v i := by dsimp [u] at hu; dsimp [v]; omega
        simp [before,hu,hv]
  have whole := sum_le_sum cover
  simp only [sum_add_distrib, sum_boole] at whole
  rw [←sum_filter u,←sum_filter v] at whole
  have sub : P.filter (fun i => i < J₀) ⊆ range J₀ := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have small : ((P.filter (fun i => i<J₀)).card:ℝ) ≤ J₀ := by
    exact_mod_cast (card_le_card sub).trans_eq (card_range J₀)
  change 3*(J₀:ℝ)+C+E < ∑ i ∈ P,w i at large
  linarith

end OMA.R_oeis_a352976_R1_H1_R2
