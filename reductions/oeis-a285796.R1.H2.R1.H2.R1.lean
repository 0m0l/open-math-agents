import OMAReductions.R_oeis_a285796_R1_H2_R1
import Mathlib

/-!
# Odd Möbius-positive splits via a periodic weight and a reflected sum

Credit: @William7743 with OpenAI Codex. Source: https://oeis.org/A285796
by Ilya Gutkovskiy, formalized by @ovolee37. This addresses the odd tail
left by @goldjoshua81-dev and @kimihiro64.

For every odd n above 2024, squarefree_count gives at least (n-1)/8
unordered splits into two positive squarefree numbers. Index by the even
member 4i+2. The square divisors 9 and 25 form one exceptional set. A
telescoping majorant on the two classes modulo six controls all remaining
prime squares. The resulting bound holds for each n, with no asymptotics.

The outstanding questions are two sufficient one-sided cancellations.
H1 uses just the first moment of the ordinary Möbius function with a
periodic mask of period 900. H2 concerns the full reflected correlation
with no mask. The zero argument contributes nothing. These hypotheses
are stronger than existence and remain open here. They imply that the
number R of unordered positive splits with both signs +1 satisfies
14400 R >= 13 (n-1). The proof uses no external numerical checks.
-/

/-!
# A square divides one arithmetic progression at spaced indices
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma even_index (odd : n%2=1) (hi : i < (n+1)/4) :
    0 < 4*i+2 ∧ 4*i+2 < n ∧ 0 < n-(4*i+2) := by omega

lemma spaced_card (S : Finset ℕ) (sub : S ⊆ range K) (dp : 0 < d)
    (space : ∀ i ∈ S, ∀ j ∈ S, i < j → d ∣ j-i) : S.card ≤ K/d+1 := by
  have sep (i : ℕ) (im : i ∈ S) (j : ℕ) (jm : j ∈ S)
      (lt : i < j) (eq : i/d=j/d) : False := by
    have lo := Nat.le_of_dvd (by omega : 0 < j-i) (space i im j jm lt)
    have a := Nat.div_add_mod i d
    have b := Nat.div_add_mod j d
    have m := Nat.mod_lt j dp
    rw [eq] at a
    omega
  rw [← card_range (K/d+1)]
  refine card_le_card_of_injOn (fun i => i/d) ?_ ?_
  · intro i im
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (sub im)).le))
  intro i im j jm e
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (sep i im j jm lt e).elim
  · exact eq
  exact (sep j jm i im lt e.symm).elim

lemma paired_square (odd : n%2=1) (od : Odd d) :
    ((range ((n+1)/4)).filter fun i =>
      d*d ∣ 4*i+2 ∨ d*d ∣ n-(4*i+2)).card ≤ 2*(((n+1)/4)/(d*d)+1) := by
  have dp : 0 < d := by obtain ⟨t,ht⟩ := od;omega
  have cp : Nat.Coprime (d*d) 4 := by
    rw [← sq,show (4:ℕ)=2^2 by decide]
    exact ((Nat.coprime_two_right.mpr od).pow_left _).pow_right _
  let I := range ((n+1)/4)
  let A := I.filter fun i => d*d ∣ 4*i+2
  let B := I.filter fun i => d*d ∣ n-(4*i+2)
  have left : A.card ≤ (n+1)/4/(d*d)+1 := by
    refine spaced_card A (filter_subset _ _) (by positivity) ?_
    intro i im j jm lt
    have h := Nat.dvd_sub (mem_filter.mp jm).2 (mem_filter.mp im).2
    apply cp.dvd_of_dvd_mul_left
    rwa [show 4*(j-i)=4*j+2-(4*i+2) by omega]
  have right : B.card ≤ (n+1)/4/(d*d)+1 := by
    refine spaced_card B (filter_subset _ _) (by positivity) ?_
    intro i im j jm lt
    have hj := even_index odd (mem_range.mp (mem_filter.mp jm).1)
    have h := Nat.dvd_sub (mem_filter.mp im).2 (mem_filter.mp jm).2
    apply cp.dvd_of_dvd_mul_left
    rwa [show 4*(j-i)=(n-(4*i+2))-(n-(4*j+2)) by omega]
  have sub : (I.filter fun i => d*d ∣ 4*i+2 ∨ d*d ∣ n-(4*i+2)) ⊆ A ∪ B := by
    intro i him
    obtain ⟨im,ia|ib⟩ := mem_filter.mp him
    · exact mem_union_left _ (mem_filter.mpr ⟨im,ia⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨im,ib⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add left right))


end MuWindow

/-!
# A rational majorant for the square divisors above five
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma divide_up (K d : ℕ) (dp : 0 < d) :
    ((K/(d*d) : ℕ) : ℚ) ≤ (K:ℚ)/((d:ℚ)*(d:ℚ)) := by
  apply (le_div_iff₀ (by positivity : 0 < (d:ℚ)*d)).mpr
  exact_mod_cast Nat.div_mul_le_self K (d*d)

lemma real_count {x : ℕ} (od : Odd d) (bound : x ≤ 2*(K/(d*d)+1)) :
    (x:ℚ) ≤ 2*((K:ℚ)/((d:ℚ)*d)+1) := by
  have dp : 0 < d := by obtain ⟨w,hw⟩ := od;omega
  have b : (x:ℚ) ≤ 2*(((K/(d*d):ℕ):ℚ)+1) := by exact_mod_cast bound
  linarith only [b,divide_up K d dp]

lemma telescope_step (z : ℚ) (hp : 0 < z) :
    1/((z+3)*(z+3)) ≤ (1/z-1/(z+6))/6 := by
  field_simp
  nlinarith

lemma telescope (L : ℕ) (z : ℚ) (hp : 0 < z) :
    (∑ j ∈ range L, 1/((z+6*j+3)*(z+6*j+3))) ≤ (1/z-1/(z+6*L))/6 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have ts := telescope_step (z+6*L) (by positivity)
    rw [show z+6*((L:ℚ)+1)=z+6*L+6 by ring]
    linarith

lemma union_prog (F : ℕ → Finset ℕ) (L K h : ℕ) (hp : 0 < h) (oh : Odd (h+3))
    (card : ∀ d : ℕ, Odd d → (F d).card ≤ 2*(K/(d*d)+1)) :
    (((range L).biUnion fun j => F (h+3+6*j)).card:ℚ) ≤
       2*((K:ℚ)/(6*h)+L) := by
  have point (j : ℕ) :
      ((F (h+3+6*j)).card:ℚ) ≤
      2*((K:ℚ)*(1/(((h:ℚ)+6*j+3)*(h+6*j+3)))+1) := by
    have od : Odd (h+3+6*j) := by rw [Nat.odd_iff] at oh ⊢;omega
    have b := real_count od (card _ od)
    push_cast at b
    rw [show (h:ℚ)+3+6*j=h+6*j+3 by ring,div_eq_mul_inv] at b
    simpa only [one_div] using b
  have hsum := telescope L (h:ℚ) (by positivity)
  have upper : (∑ j ∈ range L, (1:ℚ)/((h+6*(j:ℚ)+3)*(h+6*(j:ℚ)+3))) ≤ 1/(6*h) := by
    apply hsum.trans
    have pos : (0:ℚ) ≤ 1/(h+6*(L:ℚ)) := by positivity
    rw [show (1:ℚ)/(6*h)=1/(h:ℚ)/6 by ring]
    linarith
  calc
    _ ≤ ∑ j ∈ range L, ((F (h+3+6*j)).card:ℚ) := by
      exact_mod_cast (card_biUnion_le (s:=range L) (t:=fun j => F (h+3+6*j)))
    _ ≤ ∑ j ∈ range L, 2*((K:ℚ)*(1/(((h:ℚ)+6*j+3)*(h+6*j+3)))+1) :=
      sum_le_sum (fun j _ => point j)
    _ = 2*((K:ℚ)*(∑ j ∈ range L, (1:ℚ)/((h+6*(j:ℚ)+3)*(h+6*(j:ℚ)+3)))+L) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      rw [show (K:ℚ)/(6*h)=K*(1/(6*(h:ℚ))) by ring]
      gcongr


end MuWindow

/-!
# Cover the prime squares by the two residue classes modulo six
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma coverage (p B : ℕ) (prime : p.Prime) (pg : 7 ≤ p) (le : p ≤ B) :
    p=7 ∨ (∃ j ∈ range ((B-5)/6), p=8+3+6*j) ∨
      ∃ j ∈ range ((B-5)/6), p=10+3+6*j := by
  have op := prime.eq_two_or_odd.resolve_left (by omega)
  have np : ¬ 3 ∣ p := by
    intro bad
    exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp bad)
  have no : p%3 ≠ 0 := fun h => np (Nat.dvd_of_mod_eq_zero h)
  have odd : p%2=1 := by omega
  have one : p%6=1 ∨ p%6=5 := by omega
  by_cases e : p=7
  · exact .inl e
  by_cases a : p%6=5
  · exact .inr (.inl ⟨(p-11)/6,mem_range.mpr (by omega),by omega⟩)
  have hp1 : p%6=1 := one.resolve_right a
  exact .inr (.inr ⟨(p-13)/6,mem_range.mpr (by omega),by omega⟩)

lemma tail_card (F : ℕ → Finset ℕ) (K B : ℕ) (big : 11 ≤ B)
    (card : ∀ d : ℕ, Odd d → (F d).card ≤ 2*(K/(d*d)+1)) :
    ∃ D : Finset ℕ, (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ B → F p ⊆ D) ∧
      (D.card:ℚ) ≤ 3*(K:ℚ)/25+2*B/3 := by
  let L := (B-5)/6
  let A := (range L).biUnion fun j => F (8+3+6*j)
  let C := (range L).biUnion fun j => F (10+3+6*j)
  refine ⟨F 7 ∪ A ∪ C,?_,?_⟩
  · intro p hp h7 hB i im
    rcases coverage p B hp h7 hB with e|⟨j,jm,e⟩|⟨j,jm,e⟩
    · subst p
      exact mem_union_left _ (mem_union_left _ im)
    · subst p
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,jm,im⟩))
    subst p
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,jm,im⟩)
  have lim : 3+6*L ≤ B := by unfold L;omega
  have lim' : (3:ℚ)+6*L ≤ B := by exact_mod_cast lim
  have cx : (F 7 ∪ A ∪ C).card ≤ (F 7).card+A.card+C.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have ci : ((F 7 ∪ A ∪ C).card:ℚ) ≤ (F 7).card+(A.card:ℚ)+C.card := by
    exact_mod_cast cx
  have bx := real_count (by decide : Odd (7:ℕ)) (card 7 (by decide))
  have ba : (A.card:ℚ) ≤ 2*((K:ℚ)/(6*8)+L) := by
    simpa only [Nat.cast_ofNat] using union_prog F L K 8 (by decide) (by decide) card
  have bc : (C.card:ℚ) ≤ 2*((K:ℚ)/(6*10)+L) := by
    simpa only [Nat.cast_ofNat] using union_prog F L K 10 (by decide) (by decide) card
  norm_num at bx
  linarith only [lim', ci, bx, ba, bc, Nat.cast_nonneg (α:=ℚ) K]

lemma small_card (F : ℕ → Finset ℕ) (K : ℕ)
    (card : ∀ d : ℕ, Odd d → (F d).card ≤ 2*(K/(d*d)+1)) :
    ((F 3 ∪ F 5).card:ℚ) ≤ 31*(K:ℚ)/100+4 := by
  have a := real_count (by decide : Odd (3:ℕ)) (card 3 (by decide))
  have b := real_count (by decide : Odd (5:ℕ)) (card 5 (by decide))
  have c : ((F 3 ∪ F 5).card:ℚ) ≤ ((F 3).card:ℚ)+(F 5).card := by
    exact_mod_cast card_union_le (F 3) (F 5)
  norm_num at a b
  linarith only [a,b,c,Nat.cast_nonneg (α:=ℚ) K]


end MuWindow

/-!
# The two exceptional sets and their uniform sizes
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma sqrt_scales (hn : 2024 < n) : 45 ≤ n.sqrt ∧ 44*n.sqrt+1 ≤ n := by
  have b : 45 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  exact ⟨b,by nlinarith [Nat.sqrt_le n]⟩

lemma small_is_bad (a b : ℕ)
    (h : (3*3 ∣ b ∨ 3*3 ∣ a) ∨ (5*5 ∣ b ∨ 5*5 ∣ a)) :
    ¬ (Squarefree b ∧ Squarefree a) := by
  rintro ⟨sb,sa⟩
  have ba := Nat.squarefree_iff_prime_squarefree.mp sb
  have aa := Nat.squarefree_iff_prime_squarefree.mp sa
  rcases h with (h|h)|(h|h)
  · exact ba 3 (by decide) h
  · exact aa 3 (by decide) h
  · exact ba 5 (by decide) h
  · exact aa 5 (by decide) h

lemma square_in_cover (hn : 2024 < n) (odd : n%2=1) :
    ∃ B D : Finset ℕ,
    (B.card:ℚ) ≤ 31*(((n+1)/4:ℕ):ℚ)/100+4 ∧
    (D.card:ℚ) ≤ 3*(((n+1)/4:ℕ):ℚ)/25+2*n.sqrt/3 ∧
    ∀ i ∈ range ((n+1)/4),
    (i ∈ B ↔ ((9 ∣ 4*i+2 ∨ 9 ∣ n-(4*i+2)) ∨
      (25 ∣ 4*i+2 ∨ 25 ∣ n-(4*i+2)))) ∧
    (¬ (Squarefree (4*i+2) ∧ Squarefree (n-(4*i+2))) → i ∈ B ∨ i ∈ D) := by
  let F := fun d : ℕ => (range ((n+1)/4)).filter fun i =>
    d*d ∣ 4*i+2 ∨ d*d ∣ n-(4*i+2)
  have bound (d : ℕ) (od : Odd d) : (F d).card ≤ 2*(((n+1)/4)/(d*d)+1) :=
    paired_square odd od
  obtain ⟨D,contains,hD⟩ := tail_card F ((n+1)/4) n.sqrt
    (le_trans (by decide : 11 ≤ 45) (sqrt_scales hn).1) bound
  refine ⟨F 3 ∪ F 5,D,small_card F _ bound,hD,?_⟩
  intro i im
  constructor
  · simp only [F,mem_union,mem_filter,im,true_and]
  intro bad
  have good := even_index odd (mem_range.mp im)
  have ex : ∃ p : ℕ, p.Prime ∧ (p*p ∣ 4*i+2 ∨ p*p ∣ n-(4*i+2)) := by
    by_contra! none
    exact bad ⟨Nat.squarefree_iff_prime_squarefree.mpr (fun p hp => (none p hp).1),
      Nat.squarefree_iff_prime_squarefree.mpr (fun p hp => (none p hp).2)⟩
  obtain ⟨p,hp,div⟩ := ex
  have ub : p ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    rcases div with a|b
    · exact (Nat.le_of_dvd good.1 a).trans good.2.1.le
    exact (Nat.le_of_dvd good.2.2 b).trans (Nat.sub_le _ _)
  have ne : p ≠ 2 := by
    rintro rfl
    norm_num at div
    omega
  have od : p%2=1 := hp.eq_two_or_odd.resolve_left ne
  have hit : i ∈ F p := mem_filter.mpr ⟨im,div⟩
  have pp := hp.two_le
  rcases (by omega : p=3 ∨ p=5 ∨ 7 ≤ p) with rfl|rfl|lg
  · exact .inl (mem_union_left _ hit)
  · exact .inl (mem_union_right _ hit)
  exact .inr (contains p hp lg ub hit)

end MuWindow

/-!
# At least one eighth of the positive splits survive squarefreeness
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma budgets {B D : ℕ} (hn : 2024 < n) (odd : n%2=1)
    (b : (B:ℚ) ≤ 31*(((n+1)/4:ℕ):ℚ)/100+4)
    (d : (D:ℚ) ≤ 3*(((n+1)/4:ℕ):ℚ)/25+2*n.sqrt/3) :
    n+8*B+8*D ≤ 8*((n+1)/4)+1 ∧
    2*n+25*B+50*D ≤ 25*((n+1)/4)+2 := by
  have a : 2025 ≤ (n:ℚ) := by exact_mod_cast (by omega : 2025 ≤ n)
  have c : 44*(n.sqrt:ℚ)+1 ≤ n := by exact_mod_cast (sqrt_scales hn).2
  have e : (n:ℚ) ≤ 4*(((n+1)/4:ℕ):ℚ)+1 := by
    exact_mod_cast (by omega : n ≤ 4*((n+1)/4)+1)
  generalize hk : (n+1)/4 = K at b d e ⊢
  constructor <;> qify <;> linarith only [a,b,c,d,e]

theorem squarefree_count (hn : 2024 < n) (odd : n%2=1) :
    n-1 ≤ 8*((range ((n+1)/4)).filter fun i =>
      Squarefree (4*i+2) ∧ Squarefree (n-(4*i+2))).card := by
  let I := range ((n+1)/4)
  let G := I.filter fun i => Squarefree (4*i+2) ∧ Squarefree (n-(4*i+2))
  obtain ⟨B,D,bc,dc,spec⟩ := square_in_cover hn odd
  have inc : I ⊆ G ∪ (B ∪ D) := by
    intro i im
    by_cases sq : Squarefree (4*i+2) ∧ Squarefree (n-(4*i+2))
    · exact mem_union_left _ (mem_filter.mpr ⟨im,sq⟩)
    exact mem_union_right _ (mem_union.mpr ((spec i im).2 sq))
  have h : I.card ≤ G.card+(B.card+D.card) :=
    (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_union_le _ _) _))
  have m : I.card = (n+1)/4 := card_range _
  have l := (budgets hn odd bc dc).1
  change n-1 ≤ 8*G.card
  omega

lemma local_score (a b : ℕ) (P Q : Prop) [Decidable P] [Decidable Q]
    (hp : P → ¬ (Squarefree b ∧ Squarefree a))
    (cover : ¬ (Squarefree b ∧ Squarefree a) → P ∨ Q) :
    1+(if P then 0 else moebius b + moebius a) + moebius b*moebius a ≤
      4*(if moebius b=1 ∧ moebius a=1 then (1:ℤ) else 0) +
        (if P then 1 else 0) + 2*(if Q then 1 else 0) := by
  simp only [← moebius_ne_zero_iff_squarefree] at hp cover
  rcases moebius_eq_or a with ha|ha|ha <;>
    rcases moebius_eq_or b with hb|hb|hb <;>
    simp only [ha,hb] at hp cover ⊢ <;> split_ifs <;> norm_num at * <;> tauto

end MuWindow

/-!
# Separate a fixed periodic first moment and a reflected sign correlation
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma marker_sum (I B : Finset ℕ) :
    (∑ i ∈ I, if i ∈ B then (1:ℤ) else 0) ≤ B.card := by
  rw [sum_boole]
  exact_mod_cast card_le_card (show (I.filter fun i => i ∈ B) ⊆ B from
    fun _ im => (mem_filter.mp im).2)

theorem lower_envelope (hn : 2024 < n) (odd : n%2=1) :
    2*((n:ℤ)-1)+25*(∑ i ∈ range ((n+1)/4),
      if ((9 ∣ 4*i+2 ∨ 9 ∣ n-(4*i+2)) ∨ (25 ∣ 4*i+2 ∨ 25 ∣ n-(4*i+2)))
      then 0 else moebius (4*i+2) + moebius (n-(4*i+2)))+
    25*(∑ i ∈ range ((n+1)/4), moebius (4*i+2) * moebius (n-(4*i+2))) ≤
    100*(((range ((n+1)/4)).filter fun i =>
      moebius (4*i+2)=1 ∧ moebius (n-(4*i+2))=1).card : ℤ) := by
  obtain ⟨B,D,bc,dc,spec⟩ := square_in_cover hn odd
  have budget := (budgets hn odd bc dc).2
  let I := range ((n+1)/4)
  have score (i : ℕ) (im : i ∈ I) :
      1+(if ((9 ∣ 4*i+2 ∨ 9 ∣ n-(4*i+2)) ∨ (25 ∣ 4*i+2 ∨ 25 ∣ n-(4*i+2)))
        then 0 else moebius (4*i+2)+moebius (n-(4*i+2)))+
          moebius (4*i+2)*moebius (n-(4*i+2)) ≤
        4*(if moebius (4*i+2)=1 ∧ moebius (n-(4*i+2))=1 then (1:ℤ) else 0)+
        (if i ∈ B then 1 else 0) + 2*(if i ∈ D then 1 else 0) := by
    have h := spec i im
    have hb : i ∈ B → ¬ (Squarefree (4*i+2) ∧ Squarefree (n-(4*i+2))) :=
      fun hi => small_is_bad _ _ (h.1.mp hi)
    simp only [← h.1]
    exact local_score _ _ (i ∈ B) (i ∈ D) hb h.2
  have sum := sum_le_sum score
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at sum
  have bsum := marker_sum I B
  have dsum := marker_sum I D
  rw [sum_boole (fun i => moebius (4*i+2)=1 ∧ moebius (n-(4*i+2))=1)] at sum
  have num : 2*(n:ℤ)+25*B.card+50*D.card ≤ 25*I.card+2 := by
    dsimp [I]
    rw [card_range]
    exact_mod_cast budget
  dsimp [I] at sum bsum dsum num
  linarith only [num,bsum,dsum,sum]

theorem quantitative (hn : 2024 < n) (odd : n%2=1)
    (first : 1 ≤ (n:ℤ) + 48*(∑ i ∈ range ((n+1)/4),
      if ((9 ∣ 4*i+2 ∨ 9 ∣ n-(4*i+2)) ∨ (25 ∣ 4*i+2 ∨ 25 ∣ n-(4*i+2)))
      then 0 else moebius (4*i+2) + moebius (n-(4*i+2))))
    (second : 1 ≤ (n:ℤ) + 18*(∑ i ∈ range ((n+1)/4), moebius (4*i+2) * moebius (n-(4*i+2)))) :
    13*(n-1) ≤ 14400*((range ((n+1)/4)).filter fun i =>
      moebius (4*i+2)=1 ∧ moebius (n-(4*i+2))=1).card := by
  have lo := lower_envelope hn odd
  zify [show 1 ≤ n by omega]
  linarith only [first,second,lo]

end MuWindow

/-!
# Unfolding the odd window into sums over all arguments
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


lemma unfold_odd (odd : n%2=1) (f : ℕ → ℤ)
    (vanish : ∀ x < n, (4 ∣ x ∨ 4 ∣ n-x) → f x=0) :
    (∑ x ∈ range n, f x) =
     ∑ i ∈ range ((n+1)/4), (f (4*i+2)+f (n-(4*i+2))) := by
  let I := range ((n+1)/4)
  let b := fun i : ℕ => 4*i+2
  let a := fun i : ℕ => n-(4*i+2)
  have sub : I.image b ∪ I.image a ⊆ range n := by
    intro x xm
    rcases mem_union.mp xm with h|h <;> obtain ⟨i,im,rfl⟩ := mem_image.mp h
    · exact mem_range.mpr (even_index odd (mem_range.mp im)).2.1
    exact mem_range.mpr (by dsimp [a];omega)
  have dis : Disjoint (I.image b) (I.image a) := by
    apply disjoint_left.mpr
    intro x xb xa
    obtain ⟨i,_,rfl⟩ := mem_image.mp xb
    obtain ⟨j,jm,eq⟩ := mem_image.mp xa
    have lt := even_index odd (mem_range.mp jm)
    dsimp [a,b] at eq
    omega
  have binj : Set.InjOn b ↑I := by
    intro x _ y _ h
    dsimp [b] at h
    omega
  have ainj : Set.InjOn a ↑I := by
    intro x hx y hy h
    have lx := even_index odd (mem_range.mp hx)
    have ly := even_index odd (mem_range.mp hy)
    dsimp [a] at h
    omega
  have miss (x : ℕ) (xm : x ∈ range n) (out : x ∉ I.image b ∪ I.image a) :
      f x = 0 := by
    have hx := mem_range.mp xm
    apply vanish x hx
    by_contra! bad
    apply out
    rcases (by omega : x%4=2 ∨ (n-x)%4=2) with e|e
    · exact mem_union_left _ (mem_image.mpr
        ⟨x/4,mem_range.mpr (by omega),by dsimp [b];omega⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨(n-x)/4,mem_range.mpr (by omega),by dsimp [a];omega⟩)
  rw [← sum_subset sub miss,sum_union dis,sum_image binj,sum_image ainj,sum_add_distrib]

lemma killed {a : ℕ} (bad : 4 ∣ a ∨ 9 ∣ a ∨ 25 ∣ a) : moebius a = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro s
  have test := Nat.squarefree_iff_prime_squarefree.mp s
  rcases bad with h|h|h
  · exact test 2 (by decide) h
  · exact test 3 (by decide) h
  exact test 5 (by decide) h

lemma weight_collapse {a b : ℕ} (na : ¬ 4 ∣ a) (nb : ¬ 4 ∣ b) :
    (if 4 ∣ a ∨ 9 ∣ a ∨ 25 ∣ a then 0 else moebius b)+
    (if 4 ∣ b ∨ 9 ∣ b ∨ 25 ∣ b then 0 else moebius a) =
    if ((9 ∣ b ∨ 9 ∣ a) ∨ (25 ∣ b ∨ 25 ∣ a)) then 0 else moebius b+moebius a := by
  by_cases h : 9 ∣ a ∨ 25 ∣ a
  · have z := killed (.inr h)
    have t : (9 ∣ b ∨ 9 ∣ a) ∨ (25 ∣ b ∨ 25 ∣ a) := by tauto
    simp [t,h,z]
  by_cases g : 9 ∣ b ∨ 25 ∣ b
  · have z := killed (.inr g)
    have t : (9 ∣ b ∨ 9 ∣ a) ∨ (25 ∣ b ∨ 25 ∣ a) := by tauto
    simp [t,g,z]
  have t : ¬ ((9 ∣ b ∨ 9 ∣ a) ∨ (25 ∣ b ∨ 25 ∣ a)) := by tauto
  simp [na,nb,t,h,g]

end MuWindow

/-!
# Two one-sided moment tests with fixed congruence moduli
-/

namespace MuWindow
open Finset ArithmeticFunction
open scoped BigOperators

variable {n d i j K L N : ℕ}


theorem first_moment (odd : n%2=1) :
    (∑ x ∈ range n, if x%4=n%4 ∨ x%9=n%9 ∨ x%25=n%25 then 0 else moebius x) =
    (∑ i ∈ range ((n+1)/4),
      if ((9 ∣ 4*i+2 ∨ 9 ∣ n-(4*i+2)) ∨ (25 ∣ 4*i+2 ∨ 25 ∣ n-(4*i+2)))
      then 0 else moebius (4*i+2) + moebius (n-(4*i+2))) := by
  let f (x : ℕ) := if 4 ∣ n-x ∨ 9 ∣ n-x ∨ 25 ∣ n-x then 0 else moebius x
  have same : (∑ x ∈ range n, if x%4=n%4 ∨ x%9=n%9 ∨ x%25=n%25 then 0 else moebius x) =
      ∑ x ∈ range n, f x := by
    refine sum_congr rfl fun x xm => ?_
    have eq (d : ℕ) : x%d=n%d ↔ d ∣ n-x :=
      Nat.modEq_iff_dvd' (mem_range.mp xm).le
    simp only [f,eq]
  have vanish (x : ℕ) (_ : x < n) (bad : 4 ∣ x ∨ 4 ∣ n-x) : f x = 0 := by
    rcases bad with h|h
    · simp [f,killed (.inl h)]
    simp [f,h]
  rw [same,unfold_odd odd f vanish]
  apply sum_congr rfl
  intro i im
  have hi := even_index odd (mem_range.mp im)
  dsimp [f]
  rw [Nat.sub_sub_self hi.2.1.le]
  exact weight_collapse (by omega) (by omega)

theorem reflected (odd : n%2=1) :
    (∑ x ∈ range n, moebius x * moebius (n-x)) = 2*(∑ i ∈ range ((n+1)/4), moebius (4*i+2) * moebius (n-(4*i+2))) := by
  let f (x : ℕ) := moebius x * moebius (n-x)
  have vanish (x : ℕ) (_ : x < n) (bad : 4 ∣ x ∨ 4 ∣ n-x) : f x = 0 := by
    rcases bad with h|h <;> simp [f,killed (.inl h)]
  change (∑ x ∈ range n, f x) = _
  rw [unfold_odd odd f vanish,mul_sum]
  apply sum_congr rfl
  intro i im
  have hi := even_index odd (mem_range.mp im)
  dsimp [f]
  rw [Nat.sub_sub_self hi.2.1.le,two_mul,mul_comm (moebius (n-(4*i+2)))]

theorem positive_pairs (hn : 2024 < n) (odd : n%2=1)
    (first : 1 ≤ (n:ℤ) + 48*(∑ x ∈ range n, if x%4=n%4 ∨ x%9=n%9 ∨ x%25=n%25 then 0 else moebius x))
    (second : 1 ≤ (n:ℤ) + 9*(∑ x ∈ range n, moebius x * moebius (n-x))) :
    13*(n-1) ≤ 14400*((range ((n+1)/4)).filter fun i =>
      moebius (4*i+2)=1 ∧ moebius (n-(4*i+2))=1).card := by
  rw [first_moment odd] at first
  rw [reflected odd,← mul_assoc,show (9:ℤ)*2=18 by decide] at second
  exact quantitative hn odd first second

end MuWindow

namespace OMA.R_oeis_a285796_R1_H2_R1_H2_R1

open Finset ArithmeticFunction MuWindow

def H1 : Prop := ∀ n : ℕ, 2024 < n → n%2=1 → moebius (n-1) ≠ 1 →
    1 ≤ (n:ℤ) + 48*(∑ x ∈ range n, if x%4=n%4 ∨ x%9=n%9 ∨ x%25=n%25 then 0 else moebius x)

def H2 : Prop := ∀ n : ℕ, 2024 < n → n%2=1 → moebius (n-1) ≠ 1 →
    1 ≤ (n:ℤ) + 9*(∑ x ∈ range n, moebius x * moebius (n-x))

theorem main : H1 → H2 → OMA.R_oeis_a285796_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn odd tail
  have many := positive_pairs hn odd (h₁ n hn odd tail) (h₂ n hn odd tail)
  have pos : 0 < ((range ((n+1)/4)).filter fun i =>
      moebius (4*i+2)=1 ∧ moebius (n-(4*i+2))=1).card := by omega
  obtain ⟨i,im⟩ := card_pos.mp pos
  obtain ⟨hi,hb,ha⟩ := mem_filter.mp im
  have good := even_index odd (mem_range.mp hi)
  exact ⟨4*i+2,n-(4*i+2),good.1,good.2.2,by omega,hb,ha⟩

end OMA.R_oeis_a285796_R1_H2_R1_H2_R1
