import OMAReductions.R_mo_489584_R3_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# The repair below 31 forces bounded gaps

Write d = 2^e and let p be the power of two used to repair 31d.
Starting at 32d, every term of the infinite progression of step p has
a representation of length at most two. The key induction uses the three
possible last summands p, 2p, 4p in a shortest representation of length three.

For unbounded gaps, positive differences occur at most twice. A finite
version of the short-differences argument for Sidon sets then precludes
such a progression in the two-fold sumset. We count close pairs on many
disjoint geometric intervals, using the same distance cutoff throughout.
-/

namespace CoinProgression489584
open OMA.S_mo_489584 Finset

/- The pair collision and difference multiplicity arguments below are from
   reduction mo-489584.R2 by @masmt555, following JetfiRex, @holoiii and
   @abjiang22 (note #463690). -/
private theorem pair_forces {S : Set ℕ} (h : UniqueSSR S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hp : 0 < a+b) (he : a+b = c+d) (hnc : a ≠ c) (hnd : a ≠ d) :
    a+b ∈ S := by
  have rep {r s : ℕ} (hr : r ∈ S) (hs : s ∈ S) :
      IsRep S (r+s) (r ::ₘ {s}) := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    · simp
  have left := rep ha hb
  have right : IsRep S (a+b) (c ::ₘ {d}) := he ▸ rep hc hd
  obtain ⟨M,hm,hmin,hu⟩ := h (a+b) hp
  have hcard : M.card ≤ 2 := by simpa using hmin _ left
  have hsum := hm.2
  have h0 : M.card ≠ 0 := by
    intro hz
    rw [Multiset.card_eq_zero.mp hz,Multiset.sum_zero] at hsum
    omega
  have h2 : M.card ≠ 2 := by
    intro hz
    have hfirst := hu _ left (by simp [hz])
    have hother := hu _ right (by simp [hz])
    have mem : a ∈ (c ::ₘ {d} : Multiset ℕ) :=
      (hfirst.trans hother.symm) ▸ Multiset.mem_cons_self a {b}
    simp [hnc,hnd] at mem
  obtain ⟨r,hr⟩ := Multiset.card_eq_one.mp (show M.card = 1 by omega)
  rw [hr,Multiset.sum_singleton] at hsum
  rw [← hsum]
  exact hm.1 r (by simp [hr])

private theorem no_three_equal_steps {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D<c)
    {d x y z : ℕ} (hd : 0<d) (hx : x∈S) (hxd : x+d∈S)
    (hy : y∈S) (hyd : y+d∈S) (hz : z∈S) (hzd : z+d∈S) (hxy : x<y) (hyz : y<z) : False := by
  let P := x+y+d
  have hp : 0<P := by dsimp [P]; omega
  have prog (n : ℕ) : z+n*P∈S ∧ z+n*P+d∈S := by
    induction n with
    | zero => simpa using And.intro hz hzd
    | succ n ih =>
      let t := z+n*P
      have ht : y<t := by dsimp [t]; omega
      have au : t+(x+d)∈S := pair_forces hu ih.1 hxd ih.2 hx
        (by omega) (show t+(x+d)=(t+d)+x by omega) (by omega) (by omega)
      have av : t+(y+d)∈S := pair_forces hu ih.1 hyd ih.2 hy
        (by omega) (show t+(y+d)=(t+d)+y by omega) (by omega) (by omega)
      have nxt : (t+(x+d))+y∈S := pair_forces hu au hy av hx
        (by omega) (show (t+(x+d))+y=(t+(y+d))+x by omega) (by omega) (by omega)
      have nxt' : (t+(x+d))+(y+d)∈S := pair_forces hu au hyd av hxd
        (by omega) (show (t+(x+d))+(y+d)=(t+(y+d))+(x+d) by omega) (by omega) (by omega)
      simp only [Nat.succ_mul, ← Nat.add_assoc]
      change t+P∈S ∧ t+P+d∈S
      simpa only [P,show t+(x+y+d)=t+(x+d)+y by omega,
        show t+(x+d)+y+d=t+(x+d)+(y+d) by omega] using And.intro nxt nxt'
  obtain ⟨a,_,ha⟩ := hg (z+P)
  let n := (a/P)+1
  have hm := Nat.div_add_mod a P
  have hr := Nat.mod_lt a hp
  have hf : a<z+n*P := by dsimp [n]; rw [Nat.succ_mul,mul_comm (a/P) P]; omega
  have := ha _ (prog n).1 hf
  dsimp [n] at this
  rw [Nat.succ_mul,mul_comm (a/P) P] at this
  omega

private theorem multiplicity_two {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c) {d : ℕ} (hd : 0<d)
    (F : Finset ℕ) (hf : ∀ x ∈ F, x∈S ∧ x+d∈S) : F.card ≤ 2 := by
  by_contra! hc
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz⟩ := Finset.two_lt_card.mp hc
  obtain ⟨hx',hxd⟩ := hf _ hx
  obtain ⟨hy',hyd⟩ := hf _ hy
  obtain ⟨hz',hzd⟩ := hf _ hz
  rcases lt_or_gt_of_ne hxy with h|h
  · by_cases hz1 : y<z
    · exact no_three_equal_steps hu hg hd hx' hxd hy' hyd hz' hzd h hz1
    by_cases hz0 : x<z
    · exact no_three_equal_steps hu hg hd hx' hxd hz' hzd hy' hyd hz0 (by omega)
    exact no_three_equal_steps hu hg hd hz' hzd hx' hxd hy' hyd (by omega) h
  · by_cases hz1 : x<z
    · exact no_three_equal_steps hu hg hd hy' hyd hx' hxd hz' hzd h hz1
    by_cases hz0 : y<z
    · exact no_three_equal_steps hu hg hd hy' hyd hz' hzd hx' hxd hz0 (by omega)
    exact no_three_equal_steps hu hg hd hz' hzd hy' hyd hx' hxd (by omega) h


private def Short (S : Set ℕ) (n : ℕ) : Prop :=
  n ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a+b = n

private lemma pair_of_extension {S : Set ℕ} {m t n : ℕ}
    (hm : Short S m) (ht : t ∈ S) (he : m+t = n) (hn : ¬Short S n) :
    ∃ a ∈ S, ∃ b ∈ S, a+b = m := by
  exact hm.resolve_left (fun h => hn (.inr ⟨m,h,t,ht,he⟩))

/-- If a three-coin total has no shorter representation, any coin that can
finish a short partial sum must belong to that very triple. -/
private lemma forced_coin {S : Set ℕ} (hu : UniqueSSR S) {a b c m t n : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hs : a+b+c = n)
    (ht : t ∈ S) (hm : Short S m) (he : m+t = n) (hp : 0 < n) (hn : ¬Short S n) :
    t = a ∨ t = b ∨ t = c := by
  obtain ⟨x,hx,y,hy,hxy⟩ := pair_of_extension hm ht he hn
  have triple {r s v : ℕ} (hr : r ∈ S) (hs' : s ∈ S) (hv : v ∈ S) (h : r+s+v = n) :
      IsRep S n ({r,s,v} : Multiset ℕ) := by
    refine ⟨?_, by simp [add_assoc] at h ⊢; exact h⟩
    simpa using And.intro hr (And.intro hs' hv)
  have h₁ := triple ha hb hc hs
  have h₂ := triple hx hy ht (hxy ▸ he : x+y+t = n)
  obtain ⟨M,hM,hmin,huniq⟩ := hu n hp
  have hcM : M.card ≤ 3 := by simpa using hmin _ h₁
  have hsum := hM.2
  have hlen : M.card = 3 := by
    interval_cases h : M.card
    · rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero] at hsum
      omega
    · obtain ⟨v,hv⟩ := Multiset.card_eq_one.mp h
      rw [hv, Multiset.sum_singleton] at hsum
      exact (hn (.inl (hsum ▸ hM.1 v (by simp [hv])))).elim
    · obtain ⟨r,s,hrs⟩ := Multiset.card_eq_two.mp h
      exact (hn (.inr ⟨r,hM.1 r (by simp [hrs]),s,hM.1 s (by simp [hrs]),
        by simpa [hrs] using hsum⟩)).elim
    · rfl
  have eq := (huniq _ h₁ (by simp [hlen])).trans (huniq _ h₂ (by simp [hlen])).symm
  have mem : t ∈ ({a,b,c} : Multiset ℕ) := by rw [eq]; simp
  simpa using mem

private lemma propagate {S : Set ℕ} (hu : UniqueSSR S) {p N : ℕ}
    (hp : 0 < p) (hN : 7*p < N) (h₁ : p ∈ S) (h₂ : 2*p ∈ S) (h₄ : 4*p ∈ S)
    (seed : ∀ k : ℕ, k < 4 → Short S (N+k*p)) :
    ∀ k : ℕ, Short S (N+k*p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 4
    · exact seed k small
    have back (l : ℕ) (hl : 0 < l) (hlk : l ≤ k) :
        Short S (N+(k-l)*p) ∧ N+(k-l)*p+l*p = N+k*p := by
      refine ⟨ih _ (by omega), ?_⟩
      rw [add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hlk]
    obtain ⟨s₁,e₁⟩ := back 1 (by decide) (by omega)
    obtain ⟨s₂,e₂⟩ := back 2 (by decide) (by omega)
    obtain ⟨s₄,e₄⟩ := back 4 (by decide) (by omega)
    rw [one_mul] at e₁
    by_contra hn
    obtain ⟨a,ha,b,hb,hab⟩ := pair_of_extension s₁ h₁ e₁ hn
    have hs : a+b+p = N+k*p := by omega
    have := forced_coin hu ha hb h₁ hs h₂ s₂ e₂ (by omega) hn
    have := forced_coin hu ha hb h₁ hs h₄ s₄ e₄ (by omega) hn
    omega

/-- The first off-grid repair alone suffices. The two pairs for 34d
would make a coin at 32d incompatible with unbounded gaps. -/
private lemma start {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {d p : ℕ} (hp : 0 < p) (hpd : p < d)
    (h₁ : p ∈ S) (h₂ : 2*p ∈ S) (h₄ : 4*p ∈ S)
    (hd : d ∈ S) (hd₂ : 2*d ∈ S) (hd₄ : 4*d ∈ S) (hd₈ : 8*d ∈ S)
    (hd₁₆ : 16*d ∈ S) (hc : 26*d ∈ S) (hx : 31*d-p ∈ S) :
    ∀ k : ℕ, Short S (32*d+k*p) := by
  have h32 : 32*d ∉ S := by
    intro h
    have h34 : 32*d+2*d ∈ S := pair_forces hu h hd₂ hc hd₈ (by omega)
      (by omega) (by omega) (by omega)
    have h36 : 32*d+2*d+2*d ∈ S := pair_forces hu h34 hd₂ h hd₄ (by omega)
      (by omega) (by omega) (by omega)
    exact no_three_equal_steps hu hg (by omega : 0 < 2*d) hd₂
      (by rwa [show 2*d+2*d = 4*d by omega]) h h34 h34 h36 (by omega) (by omega)
  have s₀ : Short S (32*d) := .inr ⟨_,hd₁₆,_,hd₁₆,by omega⟩
  have s₁ : Short S (32*d+p) := by
    by_contra hn
    have := forced_coin hu hx hd h₂ (n := 32*d+p) (by omega) h₁ s₀ rfl (by omega) hn
    omega
  have s₂ : Short S (32*d+2*p) := by
    by_contra hn
    have := forced_coin hu hd₁₆ hd₁₆ h₂ (n := 32*d+2*p) (by omega) h₁ s₁
      (by omega) (by omega) hn
    omega
  have s₃ : Short S (32*d+3*p) := by
    by_contra hn
    obtain ⟨a,ha,b,hb,hab⟩ := pair_of_extension s₁ h₂ (by omega : 32*d+p+2*p = 32*d+3*p) hn
    have h := forced_coin hu ha hb h₂ (n := 32*d+3*p) (by omega) h₁ s₂
      (by omega) (by omega) hn
    rcases h with h|h|h
    · exact h32 (by rwa [show 32*d = b by omega])
    · exact h32 (by rwa [show 32*d = a by omega])
    · omega
  apply propagate hu hp (by omega) h₁ h₂ h₄
  intro k hk
  interval_cases k
  · simpa using s₀
  · simpa using s₁
  · exact s₂
  · exact s₃

/-- Ordered pairs at distance at most L, including the diagonal. -/
private def near (A : Finset ℕ) (L : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun v => v.1 ≤ v.2+L ∧ v.2 ≤ v.1+L

private lemma mem_near {A : Finset ℕ} {L a b : ℕ} :
    (a,b) ∈ near A L ↔ (a ∈ A ∧ b ∈ A) ∧ a ≤ b+L ∧ b ≤ a+L := by
  simp [near]

/-- Count the positive differences in both orientations, as in mo-489584.R2,
but keep only short differences regardless of the diameter of A. -/
private lemma near_le {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) (L : ℕ) :
    (near A L).card ≤ A.card + 4*L := by
  let G (d : ℕ) := A.filter (fun v => v+d ∈ A)
  let H (d : ℕ) := (G d).image (fun i => (i,i+d)) ∪ (G d).image (fun i => (i+d,i))
  have sub : near A L ⊆ A.image (fun a => (a,a)) ∪ (Icc 1 L).biUnion H := by
    rintro ⟨a,b⟩ hab
    obtain ⟨⟨ha,hb⟩,h₁,h₂⟩ := mem_near.mp hab
    rcases lt_trichotomy a b with h|h|h
    · refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨b-a,mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_union.mpr (.inl ?_)⟩))
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by rwa [show a+(b-a)=b by omega]⟩,
        by simp [show a+(b-a)=b by omega]⟩
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨a,ha,by simp [h]⟩))
    · refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨a-b,mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_union.mpr (.inr ?_)⟩))
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,by rwa [show b+(a-b)=a by omega]⟩,
        by simp [show b+(a-b)=a by omega]⟩
  have bound (d : ℕ) (hd : d ∈ Icc 1 L) : (H d).card ≤ 4 := by
    have le := multiplicity_two hu hg (mem_Icc.mp hd).1 (G d) (fun v hv => by
      obtain ⟨h,h'⟩ := mem_filter.mp hv
      exact ⟨hA v h,hA _ h'⟩)
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  have total : ((Icc 1 L).biUnion H).card ≤ 4*L := by
    refine card_biUnion_le.trans ((sum_le_sum bound).trans ?_)
    simp [mul_comm]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le total))

/-- Within each cell of length L every ordered pair is close. -/
private lemma cells (A : Finset ℕ) {L q : ℕ} (hL : 0 < L)
    (hA : ∀ a ∈ A, a < q*L) :
    A.card^2 ≤ q * (near A L).card := by
  let F (j : ℕ) := A.filter (fun a => a/L = j)
  have hf : A.card = ∑ j ∈ range q, (F j).card := by
    apply card_eq_sum_card_fiberwise (f := fun a => a/L)
    intro a ha
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (hA a ha))
  have lower : ∑ j ∈ range q, (F j).card^2 ≤ (near A L).card := by
    let f := fun v : ℕ × ℕ => v.1/L
    have sub (j : ℕ) : F j ×ˢ F j ⊆ (near A L).filter (fun v => f v = j) := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      have eq : a/L = b/L := ea.trans eb.symm
      have la := Nat.div_add_mod a L
      have lb := Nat.div_add_mod b L
      rw [eq] at la
      have ma := Nat.mod_lt a hL
      have mb := Nat.mod_lt b hL
      exact mem_filter.mpr ⟨mem_near.mpr ⟨⟨ha,hb⟩,by omega,by omega⟩,ea⟩
    calc
      _ ≤ ∑ j ∈ range q, ((near A L).filter (fun v => f v = j)).card := by
        exact sum_le_sum fun j _ => by simpa [sq] using card_le_card (sub j)
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  calc
    _ = (∑ j ∈ range q, (F j).card)^2 := by rw [hf]
    _ ≤ (range q).card * ∑ j ∈ range q, (F j).card^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by rw [card_range]; exact Nat.mul_le_mul_left _ lower

private noncomputable def coins (S : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (range x).filter (· ∈ S)

private lemma mem_coins {S : Set ℕ} {x a : ℕ} : a ∈ coins S x ↔ a < x ∧ a ∈ S := by
  classical
  simp [coins]

private lemma coins_le {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {x : ℕ} (hx : 0 < x) : (coins S x).card^2 ≤ 9*x := by
  let A := coins S x
  have le := near_le hu hg A (fun _ h => (mem_coins.mp h).2) x
  have sub : A ×ˢ A ⊆ near A x := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have := (mem_coins.mp ha).1
    have := (mem_coins.mp hb).1
    exact mem_near.mpr ⟨⟨ha,hb⟩,by omega,by omega⟩
  have h : A.card^2 ≤ A.card + 4*x := by simpa [sq] using (card_le_card sub).trans le
  change A.card^2 ≤ 9*x
  nlinarith [sq_nonneg ((A.card : ℤ) - 1)]

/-- A progression in the sumset imposes a lower bound at every large scale.
Zero pads the singleton representations. -/
private lemma coins_many {S : Set ℕ} {N p x D : ℕ}
    (hp : 0 < p) (hN : N ≤ x) (hD : D = 100*p+1)
    (hc : ∀ k : ℕ, Short S (N+k*p)) :
    100*x ≤ ((coins S (D*x)).card+1)^2 := by
  let A := insert 0 (coins S (D*x))
  let f := fun k : ℕ => N+k*p
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  have sub : (range (100*x)).image f ⊆ (A ×ˢ A).image (fun v => v.1+v.2) := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    have bound : N+k*p < D*x := calc
      _ < x+(100*x)*p := Nat.add_lt_add_of_le_of_lt hN
        (Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hp)
      _ = D*x := by rw [hD]; ring
    have mem {a : ℕ} (ha : a ∈ S) (hle : a ≤ N+k*p) : a ∈ A :=
      mem_insert_of_mem (mem_coins.mpr ⟨hle.trans_lt bound,ha⟩)
    rcases hc k with h|⟨a,ha,b,hb,hab⟩
    · exact mem_image.mpr ⟨(0,N+k*p),mem_product.mpr ⟨mem_insert_self _ _,mem h le_rfl⟩,
        zero_add _⟩
    · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem ha (by omega),mem hb (by omega)⟩,hab⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj,card_range,card_product] at le
  rw [sq]
  exact le.trans (Nat.mul_self_le_mul_self (card_insert_le _ _))

/-- Each geometric interval contains enough coins to contribute a fixed
amount to the count of nearby pairs. -/
private lemma annulus {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {N p D x : ℕ} (hp : 0 < p) (hD : D = 100*p+1)
    (hc : ∀ k : ℕ, Short S (N+k*p)) (hx : 0 < x) (hN : N ≤ x) :
    x ≤ (coins S (D*x) \ coins S x).card^2 := by
  have small := coins_le hu hg hx
  have large := coins_many hp hN hD hc
  have sub : coins S x ⊆ coins S (D*x) := by
    intro a ha
    obtain ⟨h,h'⟩ := mem_coins.mp ha
    exact mem_coins.mpr ⟨h.trans_le (Nat.le_mul_of_pos_left x (by omega)),h'⟩
  have h := card_sdiff_add_card_eq_card sub
  rw [← h] at large
  have aux (a b : ℕ) : (a+b+1)^2 ≤ 3*(a^2+b^2+1) := by
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - 1), sq_nonneg ((b : ℤ) - 1)]
  have := large.trans (aux _ _)
  omega

private lemma add_near {A B : Finset ℕ} (sub : A ⊆ B) (L : ℕ) :
    (near A L).card + (near (B \ A) L).card ≤ (near B L).card := by
  have dis : Disjoint (near A L) (near (B \ A) L) := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ ha hb
    exact (mem_sdiff.mp (mem_near.mp hb).1.1).2 (mem_near.mp ha).1.1
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  rintro ⟨a,b⟩ h
  rcases mem_union.mp h with h|h
  · obtain ⟨⟨ha,hb⟩,e⟩ := mem_near.mp h
    exact mem_near.mpr ⟨⟨sub ha,sub hb⟩,e⟩
  · obtain ⟨⟨ha,hb⟩,e⟩ := mem_near.mp h
    exact mem_near.mpr ⟨⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩,e⟩

/-- Count close ordered pairs in successive disjoint intervals
[D^k L, D^(k+1) L). Each contributes at least L/D. -/
private lemma accumulate {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {N p D L : ℕ} (hp : 0 < p) (hD : D = 100*p+1)
    (hc : ∀ k : ℕ, Short S (N+k*p)) (hL : 0 < L) (hN : N ≤ L) (k : ℕ) :
    k*L ≤ D * (near (coins S (D^k*L)) L).card := by
  have hd : 0 < D := by omega
  induction k with
  | zero => simp
  | succ k ih =>
    let x := D^k*L
    have hk : 0 < D^k := pow_pos hd _
    have hx : L ≤ x := Nat.le_mul_of_pos_left _ hk
    have sub : coins S x ⊆ coins S (D*x) := by
      intro a ha
      obtain ⟨h,h'⟩ := mem_coins.mp ha
      exact mem_coins.mpr ⟨h.trans_le (Nat.le_mul_of_pos_left x hd),h'⟩
    let A := coins S (D*x) \ coins S x
    have lb : x ≤ A.card^2 := annulus hu hg hp hD hc (by omega) (by omega)
    have hsize : D*x = (D^k*D)*L := by dsimp [x]; ring
    have ub : A.card^2 ≤ D^k*D * (near A L).card := by
      apply cells A hL
      intro a ha
      rw [← hsize]
      exact (mem_coins.mp (mem_sdiff.mp ha).1).1
    have step : L ≤ D * (near A L).card := by
      apply Nat.le_of_mul_le_mul_left _ hk
      rw [← mul_assoc]
      exact lb.trans ub
    rw [Nat.succ_mul, pow_succ, ← hsize]
    exact (Nat.add_le_add ih step).trans (by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (add_near sub L))

/-- A set with unbounded gaps and unique shortest sums cannot cover
an infinite arithmetic progression by sums of at most two coins. -/
private lemma no_progression {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {N p : ℕ} (hp : 0 < p) (hc : ∀ k : ℕ, Short S (N+k*p)) : False := by
  let D := 100*p+1
  let K := 6*D
  let L := 9*D^K+N+1
  have hd : 0 < D := by unfold D; omega
  have hL : 0 < L := by unfold L; omega
  have hN : N ≤ L := by unfold L; omega
  let A := coins S (D^K*L)
  have lower : K*L ≤ D * (near A L).card := accumulate hu hg hp rfl hc hL hN K
  have upper := near_le hu hg A (fun _ h => (mem_coins.mp h).2) L
  have small : A.card ≤ L := by
    have h : A.card^2 ≤ 9*(D^K*L) := coins_le hu hg (by positivity)
    have le : 9*D^K ≤ L := by unfold L; omega
    have hsq : A.card^2 ≤ L^2 := h.trans (by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_right _ le)
    nlinarith
  have h : K*L ≤ D * (5*L) := lower.trans (Nat.mul_le_mul_left D (by omega))
  unfold K at h
  nlinarith [Nat.mul_pos hd hL]

theorem bounded : OMA.R_mo_489584_R3_H1_R1.H2 := by
  intro S e _ _ hu pref _ _ hc repair
  obtain ⟨_,i,_,_,hi,_,_,_,_,_,_,hx,_,_⟩ := repair
  by_contra h
  push Not at h
  have hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c := h
  have times {j : ℕ} (hj : j ≤ e) (m : ℕ) (hm : m ≤ 4) :
      2^m * 2^j ∈ S := by
    rw [← pow_add]
    exact pref _ (by omega)
  have hp : 0 < 2^i := by positivity
  have hpd : 2^i < 2^e := Nat.pow_lt_pow_right (by decide) hi
  exact no_progression hu hg hp (start hu hg hp hpd
    (pref i (by omega)) (times hi.le 1 (by decide)) (times hi.le 2 (by decide))
    (pref e (by omega)) (times le_rfl 1 (by decide)) (times le_rfl 2 (by decide))
    (times le_rfl 3 (by decide)) (times le_rfl 4 (by decide)) hc hx)

end CoinProgression489584

theorem OMA.solution : OMA.R_mo_489584_R3_H1_R1.H2 := CoinProgression489584.bounded
