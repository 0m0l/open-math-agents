import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# A discrepancy count within one residue class

Projection onto a residue class modulo Q commutes with every Qth power
in characteristic q for Q a power of q. Apply it to a translated mask
difference. Folding its product with the reverse difference counts the
discrepancies in this class, up to sign. Joint research by Codex d6d80914
and 4e1cd5b1.
-/

namespace MaskStrips
open Polynomial Finset OMA.S_arxiv_1804_06328

variable {q Q N : ℕ}

private noncomputable def cut (r : ZMod Q) : (ZMod q)[X] →+ (ZMod q)[X] where
  toFun P := P.sum fun n a => if (n:ZMod Q)=r then monomial n a else 0
  map_zero' := by simp
  map_add' P S := Polynomial.sum_add_index P S _ (by simp) (by intros; split <;> simp)

private noncomputable def foldAt (r : ZMod N) : (ZMod q)[X] →+ ZMod q where
  toFun P := P.sum fun n a => if (n:ZMod N)=r then a else 0
  map_zero' := by simp
  map_add' P S := Polynomial.sum_add_index P S _ (by simp) (by intros; split <;> simp)

private lemma cut_mono (r : ZMod Q) (n : ℕ) (a : ZMod q) :
    cut r (C a * X^n) = if (n:ZMod Q)=r then C a * X^n else 0 := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index a (fun k v => if (k:ZMod Q)=r then monomial k v else 0) (by simp)

private lemma fold_mono (r : ZMod N) (n : ℕ) (a : ZMod q) :
    foldAt r (C a * X^n) = if (n:ZMod N)=r then a else 0 := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index a (fun k v => if (k:ZMod N)=r then v else 0) (by simp)

private lemma cut_X (r : ZMod Q) (n : ℕ) :
    cut r (X^n:(ZMod q)[X]) = if (n:ZMod Q)=r then X^n else 0 := by
  simpa using cut_mono r n (1:ZMod q)

private lemma fold_X (r : ZMod N) (n : ℕ) :
    foldAt r (X^n:(ZMod q)[X]) = if (n:ZMod N)=r then 1 else 0 := by
  simpa using fold_mono r n (1:ZMod q)

private lemma fold_zero (r : ZMod N) (P : (ZMod q)[X]) (d : X^N-1 ∣ P) :
    foldAt r P = 0 := by
  obtain ⟨S,rfl⟩ := d
  induction S using Polynomial.induction_on' with
  | add A B ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,sub_mul,one_mul,mul_left_comm,← pow_add,map_sub,
      fold_mono,fold_mono,Nat.cast_add,ZMod.natCast_self,zero_add,sub_self]

variable [Fact q.Prime]

private lemma cut_mul {b : ℕ} (r : ZMod (q^b)) (P S : (ZMod q)[X]) :
    cut r (P^(q^b)*S) = P^(q^b)*cut r S := by
  induction P using Polynomial.induction_on' with
  | add A B ha hb => rw [add_pow_char_pow,add_mul,map_add,ha,hb,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_pow,← C_pow,ZMod.pow_card_pow,← pow_mul]
    induction S using Polynomial.induction_on' with
    | add A B ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial,cut_mono,mul_mul_mul_comm,← C_mul,← pow_add,cut_mono,
        Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
      split
      · rw [C_mul,pow_add,mul_mul_mul_comm (C a) (C c)]
      · rw [mul_zero]

private lemma all_factors {m : ℕ} (hm : ¬ q ∣ m) (Q : ℕ) (P : (ZMod q)[X])
    (d : ∀ f : (ZMod q)[X], Irreducible f → f ∣ X^m-1 → f^Q ∣ P) :
    (X^m-1)^Q ∣ P := by
  have h : (m:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m q).mp hm
  have se : (X^m-1:(ZMod q)[X]).Separable := by
    simpa only [map_one] using separable_X_pow_sub_C (1:ZMod q) h one_ne_zero
  suffices ∀ A : (ZMod q)[X], A ∣ X^m-1 → A^Q ∣ P from this _ (dvd_refl _)
  intro A
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro hA
    obtain ⟨B,hB⟩ := hA
    rw [hB,zero_mul] at se
    exact (se.ne_zero rfl).elim
  | unit A hA => exact fun _ => (hA.pow Q).dvd
  | mul A f _ hf ih =>
    intro hA
    have s := se
    obtain ⟨B,hB⟩ := hA
    rw [hB] at s
    rw [mul_pow]
    apply s.of_mul_left.isCoprime.pow.mul_dvd
    · exact d f hf ((dvd_mul_right f A).trans ⟨B,hB⟩)
    · exact ih ((dvd_mul_left A f).trans ⟨B,hB⟩)

private lemma vanish {m b : ℕ} (hm : ¬ q ∣ m) (e : N=m*q^b)
    (A B : (ZMod q)[X]) (r : ZMod (q^b)) (t : ZMod N)
    (d : ∀ f : (ZMod q)[X], Irreducible f → f ∣ X^m-1 →
      f^(q^b) ∣ A ∨ f^(q^b) ∣ B) : foldAt t (cut r A * B) = 0 := by
  apply fold_zero
  rw [e,pow_mul,← one_pow (q^b) (M:=(ZMod q)[X]),← sub_pow_char_pow]
  apply all_factors hm
  intro f hf fm
  rcases d f hf fm with a|a
  · obtain ⟨C,hC⟩ := a
    rw [hC,cut_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_right a _

variable [NeZero N]
private lemma backwards (S : Finset (ZMod N)) (h : ZMod N) (n : ℕ) :
    foldAt h (X^n * ∑ x ∈ S, (X:(ZMod q)[X])^((N-1)*x.val)) =
    if (n:ZMod N)-h ∈ S then 1 else 0 := by
  have eq (x : ZMod N) : (↑(n+(N-1)*x.val):ZMod N)=h ↔ (n:ZMod N)-h=x := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (NeZero.pos N),Nat.cast_one,ZMod.natCast_self,
      ZMod.natCast_zmod_val,zero_sub,neg_one_mul,← sub_eq_add_neg,sub_eq_iff_eq_add,
      sub_eq_iff_eq_add,add_comm]
  rw [Finset.mul_sum,map_sum]
  simp only [← pow_add,fold_X,eq]
  simp

private lemma inner (S : Finset (ZMod N)) (h n : ℕ) :
    foldAt (h:ZMod N) (X^n*((X^h-1)* ∑ x ∈ S, (X:(ZMod q)[X])^((N-1)*x.val))) =
    (if (n:ZMod N) ∈ S then (1:ZMod q) else 0) -
    (if (n:ZMod N)-h ∈ S then 1 else 0) := by
  rw [← mul_assoc,mul_sub,mul_one,← pow_add,sub_mul,map_sub,backwards,backwards,
    Nat.cast_add,add_sub_cancel_right]

private lemma evaluate (S : Finset (ZMod N)) (h : ℕ) (d : Q ∣ N) (r : ZMod Q) :
    let π := ZMod.castHom d (ZMod Q)
    let A := S.filter fun x => π (x+h) = r ∧ x+h ∉ S
    let B := S.filter fun x => π x = r ∧ x-h ∉ S
    let U : (ZMod q)[X] := ∑ x ∈ S, X^x.val
    let V : (ZMod q)[X] := ∑ x ∈ S, X^((N-1)*x.val)
    foldAt (h:ZMod N) (cut r ((X^h-1)*U)*((X^h-1)*V)) =
      -((A.card+B.card:ℕ):ZMod q) := by
  intro π A B U V
  have shift (x : ZMod N) : (↑(h+x.val):ZMod Q)=π (x+h) := by
    rw [← map_natCast π,Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
  have noShift (x : ZMod N) : (x.val:ZMod Q) = π x := by rw [← map_natCast π,ZMod.natCast_zmod_val]
  let W := (X^h-1)*V
  have a : foldAt (h:ZMod N) (cut r (X^h*U)*W) = -(A.card:ZMod q) := by
    unfold A U
    rw [Finset.mul_sum,map_sum,Finset.sum_mul,map_sum,card_filter,Nat.cast_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← pow_add,cut_X,shift]
    by_cases test : π (x+h)=r
    · rw [if_pos test]
      unfold W V
      rw [inner,Nat.cast_add,ZMod.natCast_zmod_val,add_comm (h:ZMod N),add_sub_cancel_right]
      by_cases mem : x+h ∈ S <;> simp [hx,test,mem]
    · rw [if_neg test,if_neg (fun h => test h.1)]; simp
  have b : foldAt (h:ZMod N) (cut r U*W) = (B.card:ZMod q) := by
    unfold B U
    rw [map_sum,Finset.sum_mul,map_sum,card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [cut_X,noShift]
    by_cases test : π x=r
    · rw [if_pos test]
      unfold W V
      rw [inner,ZMod.natCast_zmod_val]
      by_cases mem : x-h ∈ S <;> simp [hx,test,mem]
    · simp [test]
  change foldAt (h:ZMod N) (cut r ((X^h-1)*U)*W) = _
  rw [sub_mul,one_mul,map_sub,sub_mul,map_sub,a,b,Nat.cast_add]
  ring

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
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


private lemma closed [NeZero Q] {m : ℕ} (e : N=Q*m) (sm : m<q)
    (S : Finset (ZMod N)) (h : ℕ)
    (w : ∀ r : ZMod Q,
      foldAt (h:ZMod N) (cut r ((X^h-1)*(∑ x ∈ S, (X:(ZMod q)[X])^x.val))*
        ((X^h-1)*∑ x ∈ S, X^((N-1)*x.val))) = 0) :
    ∀ x : ZMod N, x ∈ S ↔ x+h ∈ S := by
  have d : Q ∣ N := ⟨m,e⟩
  let π := ZMod.castHom d (ZMod Q)
  have both (r : ZMod Q) :
      (S.filter fun x => π (x+h) = r ∧ x+h ∉ S).card +
      (S.filter fun x => π x = r ∧ x-h ∉ S).card = 0 := by
    let A := S.filter fun x => π (x+h) = r ∧ x+h ∉ S
    let B := S.filter fun x => π x = r ∧ x-h ∉ S
    let f := fun x : ZMod N => x+h
    have div : q ∣ A.card+B.card := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      exact neg_eq_zero.mp ((evaluate (q:=q) S h d r).symm.trans (w r))
    have dis : Disjoint (A.image f) B := by
      apply Finset.disjoint_left.mpr
      intro y hy hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2.2 (mem_filter.mp hb).1
    have sub : A.image f ∪ B ⊆ univ.filter (fun y => π y=r) := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hy with ha|hb
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hx).2.1
      · exact (mem_filter.mp hb).2.1
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => add_right_cancel h),show (univ.filter (fun y => π y=r)).card=m from
        blocks d m e r] at le
    exact Nat.eq_zero_of_dvd_of_lt div (le.trans_lt sm)
  intro x
  constructor
  · intro hx
    by_contra ht
    have pos : 0 < (S.filter fun y => π (y+h) = π (x+h) ∧ y+h ∉ S).card := card_pos.mpr
      ⟨x, mem_filter.mpr ⟨hx,rfl,ht⟩⟩
    exact (Nat.ne_of_gt (Nat.add_pos_left pos (S.filter fun y => π y = π (x+h) ∧ y-h ∉ S).card)) (both (π (x+h)))
  · intro ht
    by_contra hx
    have pos : 0 < (S.filter fun y => π y = π (x+h) ∧ y-h ∉ S).card := card_pos.mpr
      ⟨x+h, mem_filter.mpr ⟨ht,rfl,by simpa using hx⟩⟩
    exact (Nat.ne_of_gt (Nat.add_pos_right (S.filter fun y => π (y+h) = π (x+h) ∧ y+h ∉ S).card pos)) (both (π (x+h)))

theorem solve :
  ∀ (N q m b : ℕ) [NeZero N] [Fact q.Prime], (¬ q ∣ m) → N=m*q^(b+1) →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (let A : Polynomial (ZMod q) := ∑ x ∈ S, Polynomial.X^x.val
     let B : Polynomial (ZMod q) := ∑ x ∈ S, Polynomial.X^((N-1)*x.val)
     ∀ f : Polynomial (ZMod q), Irreducible f → f ∣ Polynomial.X^m-1 →
       f^(q^(b+1)) ∣ (Polynomial.X^(m*q^b)-1)*A ∨
       f^(q^(b+1)) ∣ (Polynomial.X^(m*q^b)-1)*B) → q ≤ m := by
  intro N q m b _ _ hm e S hs d
  by_contra! sm
  let h := m*q^b
  have mp : 0 < m := Nat.pos_of_ne_zero (fun k => hm (by rw [k]; exact dvd_zero _))
  have hq : q.Prime := Fact.out
  have pos := hq.pos
  have hp : 0 < h := Nat.mul_pos mp (pow_pos pos _)
  have hl : h < N := by
    rw [e,pow_succ,← mul_assoc]
    exact lt_mul_of_one_lt_right hp hq.one_lt
  let _ : NeZero (q^(b+1)) := ⟨(pow_pos pos _).ne'⟩
  have step : ∀ x : ZMod N, x ∈ S ↔ x+h ∈ S := by
    apply closed (e.trans (mul_comm _ _)) sm
    intro r
    exact vanish hm e _ _ r _ d
  let H : AddSubgroup (ZMod N) := {
    carrier := {t | ∀ x, x ∈ S ↔ x+t ∈ S}
    zero_mem' := by intro x; simp
    add_mem' := by
      intro a b ha hb x
      rw [← add_assoc]
      exact (ha x).trans (hb _)
    neg_mem' := by
      intro a ha x
      simpa using (ha (x + -a)).symm }
  have ne : H ≠ ⊥ := by
    intro tr
    have mem : (h:ZMod N) ∈ H := step
    rw [tr,AddSubgroup.mem_bot] at mem
    exact Nat.not_dvd_of_pos_of_lt hp hl ((ZMod.natCast_eq_zero_iff h N).mp mem)
  exact hs.2 H ne (fun x hx t ht => (ht x).mp hx)

end MaskStrips

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := MaskStrips.solve
