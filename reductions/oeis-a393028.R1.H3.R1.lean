import OMAReductions.R_oeis_a393028_R1

/-!
# A393028, step R1.H3. Three free final powers and a fifth-power exceptional set

Credit: @sturdy4days with Codex (gpt-6.3-astra). Apache-2.0.
Alberto Zanoni's https://oeis.org/A393028. Statement by Sudharsan Rajendiran,
parent reduction by @minimumnz. We work throughout without a leading one.

The first premise is a bounded prefix table. A previously verified superset
is the interval 514584 through 440000000 in PlainInitial.lean:
https://github.com/sturdy4days/open-math-agents/tree/138d2760ae0412deb9b1d29dc1e631c8e146bb8d/research/raw-counts

The second premise concerns only exponents at least five. A missing target
at scale t would force at least 512 t^12 / (273 D) different missing
prefixes, where D is the largest divisor count through 22 t^12.
The rows of cubes translated by fourth powers can intersect. We first
use Cauchy-Schwarz to count their distinct sums, then use those sums as
translations of a square row and apply the same estimate again.
The complementary divisor argument develops the two-power approach of
@bjquinn (#274826) and our A393030 calculation:
https://github.com/sturdy4days/open-math-agents/tree/1e1cbdf2a34ecc6819b62fd6130f168fff8090b2/research/mixed-powers
-/

namespace OMA.R_oeis_a393028_R1_H3_R1
open OMA.S_oeis_a393028

/-- A finite interval of sums with no square and no base one. -/
def H1 : Prop :=
  ∀ r : ℕ, 1000000 ≤ r → r ≤ 191000000 →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r

/-- Count exceptions only in the indicated interval. The universal j
can equivalently be taken to maximize the divisor count in its range. -/
def H2 : Prop :=
  ∀ t : ℕ, 16 ≤ t → ∀ j : ℕ, 1 ≤ j → j ≤ 22*t^12 →
    8 * j.divisors.card *
      Set.ncard {r : ℕ | 4*t^12 ≤ r ∧ r ≤ 64*t^12 ∧
        ¬ ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 5 ≤ p.2) ∧
          L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (L.map (fun p => p.1 ^ p.2)).sum = r} ≤ 15*t^12

/-- A pair of translated rows. If b = a + d then d and the
complementary factor of the difference both determine the collision. -/
lemma overlap (B : Finset ℕ) (pos : ∀ a ∈ B, 0 < a)
    (k : ℕ) (hk : k ≠ 0) (f : ℕ → ℕ → ℕ)
    (factor : ∀ d a, (a+d)^k = a^k + d * f d a)
    (large : ∀ d a, 0 < a → d < f d a)
    (mono : ∀ d, StrictMono (f d))
    (u v : ℕ) (h : u < v) :
    2 * ((B.image (fun b => b^k + u)) ∩ (B.image (fun a => a^k + v))).card ≤
      (v-u).divisors.card := by
  let S := (B.image (fun b => b^k + u)) ∩ (B.image (fun a => a^k + v))
  have witnesses : ∀ x ∈ S, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
      v-u = d * f d a ∧ x = a^k + v := by
    intro x hx
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hu
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
    have hab : a < b := (Nat.pow_lt_pow_iff_left hk).mp (by omega)
    refine ⟨a,b-a,pos _ ha,by omega,?_,he.symm⟩
    have hs := factor (b-a) a
    rw [Nat.add_sub_of_le hab.le] at hs
    omega
  choose! a d ha hd he hx using witnesses
  let q := fun x => f (d x) (a x)
  have eq (x) (h₁ : x ∈ S) : v-u = d x * q x := he x h₁
  have lt (x) (h₁ : x ∈ S) : d x < q x := large _ _ (ha x h₁)
  have inj : Set.InjOn d (↑S : Set ℕ) := by
    intro x h₁ y h₂ hxy
    have hh := (eq x h₁).symm.trans (eq y h₂)
    have hq : q x = q y := Nat.eq_of_mul_eq_mul_left (hd x h₁) (by rw [hxy]; rwa [hxy] at hh)
    unfold q at hq
    rw [hxy] at hq
    rw [hx x h₁,hx y h₂,(mono _).injective hq]
  have inj' : Set.InjOn q (↑S : Set ℕ) := by
    intro x h₁ y h₂ hxy
    have hh := (eq x h₁).symm.trans (eq y h₂)
    rw [← hxy] at hh
    exact inj h₁ h₂ (Nat.eq_of_mul_eq_mul_right (lt_trans (hd x h₁) (lt x h₁)) hh)
  have dis : Disjoint (S.image d) (S.image q) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,h₁,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,h₂,hxy⟩ := Finset.mem_image.mp hz'
    have hh := (eq x h₁).symm.trans (eq y h₂)
    rw [hxy, Nat.mul_comm (d y)] at hh
    have h' := Nat.eq_of_mul_eq_mul_left (hd x h₁) hh
    have := lt x h₁
    have := lt y h₂
    omega
  have sub : S.image d ∪ S.image q ⊆ (v-u).divisors := by
    intro z hz
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨x,h₁,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨q x,eq x h₁⟩
    · obtain ⟨x,h₁,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨d x,(eq x h₁).trans (Nat.mul_comm _ _)⟩
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_iff.mpr inj,
    Finset.card_image_iff.mpr inj'] at this
  rw [two_mul]
  exact this

lemma square_overlap (B : Finset ℕ) (pos : ∀ a ∈ B, 0 < a) (u v : ℕ) (h : u < v) :
    2 * ((B.image (fun b => b^2 + u)) ∩ (B.image (fun a => a^2 + v))).card ≤
      (v-u).divisors.card := by
  apply overlap B pos 2 (by decide) (fun d a => 2*a + d) _ _ _ u v h
  · intros; ring
  · intros; omega
  · intro d x y hxy; dsimp; omega

lemma cube_overlap (C : Finset ℕ) (pos : ∀ a ∈ C, 0 < a) (u v : ℕ) (h : u < v) :
    2 * ((C.image (fun c => c^3 + u)) ∩ (C.image (fun a => a^3 + v))).card ≤
      (v-u).divisors.card := by
  apply overlap C pos 3 (by decide) (fun d a => 3*a^2 + 3*d*a + d^2) _ _ _ u v h
  · intros; ring
  · intro d a ha
    have ht : 1 ≤ a^2 := Nat.one_le_pow _ _ ha
    have hu : d ≤ d^2 := Nat.le_pow (by decide)
    omega
  · intro d x y hxy
    have hs := Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)
    have hm := Nat.mul_le_mul_left (3*d) hxy.le
    dsimp; omega

/-- Count incidences and ordered pairs of incidences with a common sum.
There is no restriction on how many rows meet a given point. -/
lemma row_bound (I : Finset ℕ) (R : ℕ → Finset ℕ) (w K : ℕ)
    (hi : 0 < I.card) (size : ∀ i ∈ I, (R i).card = w)
    (meet : ∀ i ∈ I, ∀ j ∈ I, i < j → (R i ∩ R j).card ≤ K) :
    I.card * w^2 ≤ (I.biUnion R).card * (w + I.card*K) := by
  let S := I.biUnion R
  let m := fun x : ℕ => ∑ i ∈ I, if x ∈ R i then (1 : ℕ) else 0
  have count (f : ℕ → ℕ) :
      ∑ x ∈ S, m x * f x = ∑ i ∈ I, ∑ x ∈ R i, f x := by
    simp only [m, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i h
    rw [← Finset.sum_filter]
    have hu : S.filter (fun x => x ∈ R i) = R i := by
      ext x
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hx => Finset.mem_biUnion.mpr ⟨i,h,hx⟩)
    rw [hu]
  have total : ∑ x ∈ S, m x = I.card * w := by
    simpa [Finset.sum_congr rfl size] using count (fun _ => 1)
  have pairs (i : ℕ) : ∑ x ∈ R i, m x = ∑ j ∈ I, (R i ∩ R j).card := by
    dsimp only [m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.card_filter]
    congr 1
  have row (i : ℕ) (hi' : i ∈ I) : ∑ x ∈ R i, m x ≤ w + I.card*K := by
    rw [pairs]
    calc
      _ ≤ ∑ j ∈ I, ((if i = j then w else 0) + K) := by
        apply Finset.sum_le_sum
        intro j hj
        rcases lt_trichotomy i j with h|rfl|h
        · rw [if_neg h.ne,zero_add]; exact meet i hi' j hj h
        · simp [size i hi']
        · rw [if_neg h.ne',zero_add, Finset.inter_comm]; exact meet j hj i hi' h
      _ = _ := by simp [Finset.sum_add_distrib,hi']
  have energy : ∑ x ∈ S, m x ^ 2 ≤ I.card * (w + I.card*K) := by
    simp only [sq, count m]
    exact (Finset.sum_le_sum row).trans_eq (by simp)
  have cs : (I.card*w)^2 ≤ S.card * (I.card * (w + I.card*K)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) m
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,total] at h
    exact h.trans (Nat.mul_le_mul_left S.card energy)
  apply Nat.le_of_mul_le_mul_left _ hi
  change I.card * (I.card * w^2) ≤ I.card * (S.card * (w + I.card*K))
  calc
    _ = (I.card*w)^2 := by ring
    _ ≤ _ := cs.trans_eq (by ring)

/-- Eliminate the intermediate cardinal A. At t ≥ 16 the loss in the
second application from imperfect disjointness in the first is small. -/
lemma combine (t K A W : ℕ) (ht : 16 ≤ t) (hk : 1 ≤ K)
    (h₁ : t^3 * (t^4)^2 ≤ A * (t^4 + t^3*K))
    (h₂ : A * (t^6)^2 ≤ W * (t^6 + A*K)) :
    256*t^12 ≤ 273*W*K := by
  have tp : 0 < t := by omega
  have e : t^8 ≤ A*(t+K) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^3 by positivity)
    calc
      _ = t^3 * (t^4)^2 := by ring
      _ ≤ _ := h₁.trans_eq (by ring)
  have ap : 0 < A := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at e; exact (by positivity : 0 < t^8).not_ge e)
  have small : 256 * (t+K) ≤ 17 * t^2 * K := by
    have m := Nat.mul_le_mul_left t ht
    have s := Nat.pow_le_pow_left ht 2
    have a := Nat.mul_le_mul_left t hk
    nlinarith only [Nat.mul_le_mul_right K m,Nat.mul_le_mul_right K s,a]
  have eq : 256*t^6 ≤ 17*A*K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    calc
      _ = 256*t^8 := by ring
      _ ≤ 256*(A*(t+K)) := Nat.mul_le_mul_left _ e
      _ = A*(256*(t+K)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left A small).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ ap
  calc
    _ = 256*(A*(t^6)^2) := by ring
    _ ≤ 256*(W*(t^6 + A*K)) := Nat.mul_le_mul_left 256 h₂
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left W eq]

set_option maxHeartbeats 1400000 in
/-- Count distinct square + cube + fourth power sums. Their three
bases range in [t^6,2t^6), [t^4,2t^4), [t^3,2t^3), respectively. -/
lemma sums (t K : ℕ) (ht : 16 ≤ t) (hk : 1 ≤ K)
    (bound : ∀ j : ℕ, 1 ≤ j → j ≤ 22*t^12 → j.divisors.card ≤ 2*K+1) :
    ∃ W : Finset ℕ, 256*t^12 ≤ 273*W.card*K ∧
      ∀ w ∈ W, 3*t^12 ≤ w ∧ w ≤ 28*t^12 ∧
        ∃ b c d : ℕ, t^3 ≤ d ∧ d < c ∧ c < b ∧ w = d^4 + c^3 + b^2 := by
  have tp : 0 < t := by omega
  let B := Finset.Ico (t^6) (2*t^6)
  let C := Finset.Ico (t^4) (2*t^4)
  let D := Finset.Ico (t^3) (2*t^3)
  let V := D.image (fun d => d^4)
  let A := V.biUnion (fun z => C.image (fun c => c^3 + z))
  let W := A.biUnion (fun y => B.image (fun b => b^2 + y))
  have bsz : B.card = t^6 := by rw [Nat.card_Ico]; omega
  have csz : C.card = t^4 := by rw [Nat.card_Ico]; omega
  have vsz : V.card = t^3 := by
    rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 4 ≠ 0)), Nat.card_Ico]
    omega
  have vp : 0 < V.card := by rw [vsz]; positivity
  have bc : ∀ b ∈ B, 0 < b := fun _ h =>
    (show 0 < t^6 by positivity).trans_le (Finset.mem_Ico.mp h).1
  have cc : ∀ c ∈ C, 0 < c := fun _ h =>
    (show 0 < t^4 by positivity).trans_le (Finset.mem_Ico.mp h).1
  have vr (z : ℕ) (hz : z ∈ V) : t^12 ≤ z ∧ z ≤ 16*t^12 := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hd
    exact ⟨(show t^12 = (t^3)^4 by ring).trans_le (Nat.pow_le_pow_left lo _),
      (Nat.pow_le_pow_left hi.le 4).trans_eq (by ring)⟩
  have ar (y : ℕ) (hy : y ∈ A) : 2*t^12 ≤ y ∧ y ≤ 24*t^12 := by
    obtain ⟨z,hz,hcmem⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hcmem
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hc
    have := vr _ hz
    have h₁ : t^12 ≤ c^3 :=
      (show t^12 = (t^4)^3 by ring).trans_le (Nat.pow_le_pow_left lo _)
    have h₂ : c^3 ≤ 8*t^12 := (Nat.pow_le_pow_left hi.le 3).trans_eq (by ring)
    omega
  have first : t^3 * (t^4)^2 ≤ A.card * (t^4 + t^3*K) := by
    rw [← vsz]
    refine row_bound V (fun z => C.image (fun c => c^3 + z)) _ K vp ?_ ?_
    · intro z _
      refine (Finset.card_image_of_injective C ?_).trans csz
      intro a b h
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.add_right_cancel h)
    · intro i hi j hj hij
      have hi' := vr _ hi
      have hj' := vr _ hj
      have hh := (cube_overlap C cc _ _ hij).trans (bound _ (by omega) (by omega))
      omega
  have ap : 0 < A.card := by
    by_contra! h
    rw [show A.card = 0 by omega,zero_mul] at first
    exact (by positivity : 0 < t^3 * (t^4)^2).not_ge first
  have second : A.card * (t^6)^2 ≤ W.card * (t^6 + A.card*K) := by
    refine row_bound A (fun y => B.image (fun b => b^2 + y)) _ K ap ?_ ?_
    · intro y _
      refine (Finset.card_image_of_injective B ?_).trans bsz
      intro a b h
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel h)
    · intro i hi j hj hij
      have hi' := ar _ hi
      have hj' := ar _ hj
      have hh := (square_overlap B bc _ _ hij).trans (bound _ (by omega) (by omega))
      omega
  refine ⟨W, combine t K _ _ ht hk first second, ?_⟩
  intro w hw
  obtain ⟨y,hy,hbmem⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hbmem
  obtain ⟨bl,bh⟩ := Finset.mem_Ico.mp hb
  have h₁ : t^12 ≤ b^2 :=
    (show t^12 = (t^6)^2 by ring).trans_le (Nat.pow_le_pow_left bl _)
  have h₂ : b^2 ≤ 4*t^12 := (Nat.pow_le_pow_left bh.le 2).trans_eq (by ring)
  have := ar _ hy
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨z,hz,hcmem⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hcmem
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨dl,dh⟩ := Finset.mem_Ico.mp hd
  obtain ⟨cl,ch⟩ := Finset.mem_Ico.mp hc
  have hdc : 2*t^3 ≤ t^4 :=
    (Nat.mul_le_mul_right _ (show 2 ≤ t by omega)).trans_eq (by ring)
  have hcb : 2*t^4 ≤ t^6 :=
    (Nat.mul_le_mul_right _ (show 2 ≤ t^2 by nlinarith)).trans_eq (by ring)
  exact ⟨b,c,d,dl,by omega,by omega,by ring⟩

/-- A small enough remainder automatically puts the prefix before b. -/
lemma room {r b k : ℕ} (hk : k ≠ 0) (h : r < b^k)
    (witness : ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ k ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r) :
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ k ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r := by
  obtain ⟨L,hp,ord,total⟩ := witness
  refine ⟨L,?_,ord,total⟩
  intro p hmem
  obtain ⟨lo,he⟩ := hp p hmem
  have hm : p.1 ^ p.2 ∈ L.map (fun a => a.1 ^ a.2) := List.mem_map.mpr ⟨p,hmem,rfl⟩
  have le := List.le_sum_of_mem hm
  rw [total] at le
  exact ⟨lo,(Nat.pow_lt_pow_iff_left hk).mp
    ((Nat.pow_le_pow_right (by omega : 0 < p.1) he).trans_lt (le.trans_lt h)),he⟩

lemma adjoin {r b k a : ℕ} (hb : 2 ≤ b) (ha : b < a)
    (witness : ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ k+1 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r) :
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < a ∧ k ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r+b^k := by
  obtain ⟨L,hp,ord,total⟩ := witness
  refine ⟨L++[(b,k)],?_,List.pairwise_append.mpr ⟨ord,by simp,?_⟩,by simp [total]⟩
  · intro p hmem
    rcases List.mem_append.mp hmem with h|h
    · obtain ⟨lo,lt,he⟩ := hp _ h
      exact ⟨lo,lt.trans ha,by omega⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hb,ha,le_rfl⟩
  · intro p h q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (hp p h).2

lemma finish {n a : ℕ} (hn : 0 < n)
    (witness : ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < a ∧ 2 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = n) :
    ∃ L, IsRep n L ∧ ∀ p ∈ L, 1 < p.1 := by
  obtain ⟨L,hp,ord,total⟩ := witness
  refine ⟨L,⟨?_,?_,ord,total,?_⟩,fun p h => (hp p h).1⟩
  · rintro rfl
    exact hn.ne total
  · intro p h
    exact ⟨le_trans (by decide : 1 ≤ 2) (hp p h).1, (hp p h).2.2⟩
  · cases L with
    | nil => simp
    | cons p l =>
      have : 2 ≤ p.1 := (hp p (by simp)).1
      simp [show p.1 ≠ 1 by omega]

/-- Insert a final square after the finite cube-prefix table. -/
theorem low (tab : H1) (n : ℕ) (hn : 214080822250000 ≤ n) (hu : n < 32*16^12) :
    ∃ L, IsRep n L ∧ ∀ p ∈ L, 1 < p.1 := by
  let b := Nat.sqrt (n-1000000)
  have hb : b^2 ≤ n-1000000 ∧ n-1000000 < (b+1)^2 := Nat.eq_sqrt'.mp rfl
  have lb : 1000 ≤ b := Nat.le_sqrt.mpr (by omega)
  have ub : b < 95000000 := Nat.sqrt_lt.mpr (by omega)
  let r := n-b^2
  have e : n = r+b^2 := (Nat.sub_add_cancel (hb.1.trans (Nat.sub_le _ _))).symm
  have lo : 1000000 ≤ r := by unfold r; omega
  have hi : r ≤ 191000000 := by
    have := hb.2
    rw [show (b+1)^2 = b^2 + 2*b + 1 by ring] at this
    omega
  have fit : r < b^3 := lt_of_lt_of_le (by omega : r < 1000^3) (Nat.pow_le_pow_left lb _)
  have pre := room (by decide : 3 ≠ 0) fit (tab r lo hi)
  have rep := adjoin (k := 2) (by omega : 2 ≤ b) (Nat.lt_succ_self b) pre
  rw [← e] at rep
  exact finish (by omega) rep

lemma scale (n : ℕ) (hn : 32*16^12 ≤ n) :
    ∃ t : ℕ, 16 ≤ t ∧ 32*t^12 ≤ n ∧ n < 67*t^12 := by
  let P := fun t : ℕ => 32*t^12 ≤ n
  let t := Nat.findGreatest P n
  have ht : 16 ≤ t := Nat.le_findGreatest (P := P) (by omega) hn
  have lo : 32*t^12 ≤ n := Nat.findGreatest_spec (P := P) (m := 16) (by omega) hn
  have hi : n < 32*(t+1)^12 := by
    by_contra! bad
    have le : t+1 ≤ (t+1)^12 := Nat.le_pow (by decide)
    exact Nat.findGreatest_is_greatest (P := P) (k := t+1) (Nat.lt_succ_self t) (by omega) bad
  refine ⟨t,ht,lo,hi.trans_le ?_⟩
  have h := Nat.pow_le_pow_left (by omega : 16*(t+1) ≤ 17*t) 12
  rw [mul_pow,mul_pow] at h
  omega

set_option maxHeartbeats 1200000 in
/-- Quantitative obstruction. The integer j can be taken to maximize
the divisor count before the missing set is even inspected. -/
theorem obstruction (t n : ℕ) (ht : 16 ≤ t) (lo : 32*t^12 ≤ n) (hi : n < 67*t^12)
    (bad : ¬ ∃ L, IsRep n L ∧ ∀ p ∈ L, 1 < p.1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 22*t^12 ∧ 512*t^12 ≤ 273*j.divisors.card *
      Set.ncard {r : ℕ | 4*t^12 ≤ r ∧ r ≤ 64*t^12 ∧
        ¬ ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 5 ≤ p.2) ∧
          L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (L.map (fun p => p.1 ^ p.2)).sum = r} := by
  have big := Nat.pow_le_pow_left ht 12
  have two : 2 ∈ Finset.Icc 1 (22*t^12) := Finset.mem_Icc.mpr ⟨by decide,by omega⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (22*t^12))
    (fun m => m.divisors.card) ⟨2,two⟩
  obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
  refine ⟨j,jl,ju,?_⟩
  let K := j.divisors.card / 2
  have hj2 : 2 ≤ j.divisors.card :=
    (show 2 = (Nat.divisors 2).card by decide).trans_le (hmax 2 two)
  have hk : 1 ≤ K := by dsimp [K]; omega
  have bound : ∀ a : ℕ, 1 ≤ a → a ≤ 22*t^12 → a.divisors.card ≤ 2*K+1 := by
    intro a ha hb
    have h : a.divisors.card ≤ j.divisors.card := hmax a (Finset.mem_Icc.mpr ⟨ha,hb⟩)
    unfold K
    omega
  obtain ⟨W,hw,mem⟩ := sums t K ht hk bound
  let R := W.image (fun w => n-w)
  let E := {r : ℕ | 4*t^12 ≤ r ∧ r ≤ 64*t^12 ∧
        ¬ ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 5 ≤ p.2) ∧
          L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (L.map (fun p => p.1 ^ p.2)).sum = r}
  have finite : E.Finite :=
    (Set.finite_Iic (64*t^12)).subset (fun _ h => h.2.1)
  have card : R.card = W.card := by
    refine Finset.card_image_iff.mpr ?_
    intro x hx y hy eq
    have ax := (mem x hx).2.1
    have ay := (mem y hy).2.1
    dsimp at eq
    omega
  have incl : (↑R : Set ℕ) ⊆ E := by
    intro r hr
    obtain ⟨w,h,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨wl,wu,b,c,d,dl,dc,cb,we⟩ := mem w h
    refine ⟨by omega,by omega,?_⟩
    intro good
    have dmin := Nat.pow_le_pow_left ht 3
    have fit : n-w < d^5 := by
      calc
        _ < 65*t^12 := by omega
        _ ≤ t^3*t^12 := Nat.mul_le_mul_right _ (by omega)
        _ = (t^3)^5 := by ring
        _ ≤ _ := Nat.pow_le_pow_left dl _
    have f := room (by decide : 5 ≠ 0) fit good
    have g := adjoin (k := 4) (by omega : 2 ≤ d) dc f
    have h' := adjoin (k := 3) (by omega : 2 ≤ c) cb g
    have hh := adjoin (k := 2) (by omega : 2 ≤ b) (Nat.lt_succ_self b) h'
    rw [show n-w+d^4+c^3+b^2 = n by omega] at hh
    exact bad (finish (by omega) hh)
  have he := Set.ncard_le_ncard incl finite
  rw [Set.ncard_coe_finset,card] at he
  have hkj : 2*K ≤ j.divisors.card := by dsimp [K]; omega
  calc
    _ ≤ 2 * (273*W.card*K) := by omega
    _ = 273*(2*K)*W.card := by ring
    _ ≤ 273*j.divisors.card*E.ncard := Nat.mul_le_mul (Nat.mul_le_mul_left 273 hkj) he

theorem main : H1 → H2 → OMA.R_oeis_a393028_R1.H3 := by
  intro tab density n hn
  by_cases h : n < 32*16^12
  · exact low tab n hn h
  obtain ⟨t,ht,lo,hi⟩ := scale n (by omega)
  by_contra bad
  obtain ⟨j,jl,ju,many⟩ := obstruction t n ht lo hi bad
  have few := density t ht j jl ju
  have tp : 0 < t := by omega
  have pos : 0 < t^12 := by positivity
  linarith only [many,few,pos]
end OMA.R_oeis_a393028_R1_H3_R1
