import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# An obstruction from the count of one class of differences

Suppose every occupancy modulo q p^a is divisible by p. The number of
ordered pairs with difference 1 modulo q p^a is then divisible by p².
On the other hand every one of the p q^b possible differences is a
unit with the same multiplicity, either 1 or 2. This is impossible for
odd p. Joint work with Codex 4e1cd5b1.
-/

namespace OddPopulation
open OMA.S_arxiv_1804_06328 Finset
variable {N m : ℕ} [NeZero N] [NeZero m] {S : Finset (ZMod N)}

private lemma blocks (d : m ∣ N) (n : ℕ) (e : N=m*n) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=1)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=1)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (1-i)
    change f x=1-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)

private lemma product (p : ℕ) (f : ZMod N →+* ZMod m)
    (pop : ∀ i : ℕ, p ∣ (S.filter (fun x => x.val % m = i)).card) :
    p^2 ∣ ∑ y : ZMod N with f y=1, nu S y := by
  let A (i : ZMod m) := S.filter (fun x => f x=i)
  have P (i) : p ∣ (A i).card := by
    have eq : A i=S.filter (fun x => x.val % m = i.val) := by
      unfold A
      apply filter_congr
      intro x _
      have a : (f x).val=x.val%m := by
        rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
      rw [← a]
      exact ⟨fun h => by rw [h],fun h => by simpa using congrArg (fun n : ℕ => (n:ZMod m)) h⟩
    rw [eq]
    exact pop _
  let B := (S ×ˢ S).filter (fun t => f (t.1-t.2)=1)
  have eq : B.card = ∑ y : ZMod N with f y=1, nu S y := by
    rw [card_eq_sum_card_fiberwise (s:=B) (t:=univ.filter (fun y => f y=1))
      (f:=fun t => t.1-t.2) (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)]
    refine sum_congr rfl fun y h => ?_
    unfold B nu
    congr 1
    ext t
    simp only [mem_filter]
    constructor
    · exact fun a => ⟨a.1.1,a.2.symm⟩
    · exact fun a => ⟨⟨a.1,by rw [← a.2]; exact (mem_filter.mp h).2⟩,a.2.symm⟩
  rw [← eq,card_eq_sum_card_fiberwise (s:=B) (t:=univ) (f:=fun t => f t.2)
    (fun _ _ => mem_univ _)]
  apply dvd_sum
  intro i _
  have piece : B.filter (fun t => f t.2=i) = A (1+i) ×ˢ A i := by
    ext t
    simp only [B,A,mem_filter,mem_product,map_sub,sub_eq_iff_eq_add]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,a⟩,b⟩
      exact ⟨⟨hx,a.trans (by rw [b])⟩,hy,b⟩
    · rintro ⟨⟨hx,a⟩,hy,b⟩
      exact ⟨⟨⟨hx,hy⟩,by rw [a,b]⟩,b⟩
  rw [piece,card_product,pow_two]
  exact Nat.mul_dvd_mul (P _) (P _)

theorem exclude :
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < p → 0 < a →
    N = q^(b+1)*p^(a+1) → ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    0 < nu S 1 → nu S 1 ≤ 2 →
    (∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (q*p^a) = i)).card) → False := by
  intro N p q a b _ hp hq ne gt ap e S us pos small pop
  let m := q*p^a
  let n := p*q^b
  have _ : NeZero m := ⟨Nat.ne_of_gt (Nat.mul_pos hq.pos (pow_pos hp.pos _))⟩
  have em : N=m*n := by rw [e,pow_succ,pow_succ p]; unfold m n; ring
  have d : m ∣ N := ⟨n,em⟩
  let f := ZMod.castHom d (ZMod m)
  have unit (y : ZMod N) (h : f y=1) : IsUnit y := by
    have v : IsUnit (y.val:ZMod m) := by
      rw [← map_natCast f,ZMod.natCast_zmod_val,h]
      exact isUnit_one
    have cp := (ZMod.isUnit_iff_coprime _ _).mp v
    rw [show m=q*p^a from rfl,Nat.coprime_mul_iff_right] at cp
    have ca : y.val.Coprime p := cp.2.of_dvd_right (dvd_pow_self _ ap.ne')
    have z : y.val.Coprime N := (congrArg (Nat.Coprime y.val) e).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨cp.1.pow_right _,ca.pow_right _⟩)
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr z
  have eq : (∑ y : ZMod N with f y=1, nu S y) = n*nu S 1 := by
    calc
      _ = ∑ _y : ZMod N with f _y=1, nu S 1 := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨u,rfl⟩ := unit y (mem_filter.mp hy).2
        simpa using us u 1
      _ = _ := by rw [sum_const,blocks d n em,smul_eq_mul]
  have z := product p f pop
  rw [eq,show n = p*q^b from rfl,mul_assoc,pow_two] at z
  have l := Nat.dvd_of_mul_dvd_mul_left hp.pos z
  rcases hp.dvd_mul.mp l with h|h
  · exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  · have := Nat.le_of_dvd pos h
    omega

end OddPopulation

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := OddPopulation.exclude
