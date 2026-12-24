import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1
-- Credit: @bjquinn

/-!
# A gap between two observation times in short-code streaming

A prefix is viable if it can still be extended to a complete table with a
short description. At address width n, suppose a fast one-pass machine with
4n+2 bits of state can report viability from bit 2n onward. Then the next
n bits are a certificate of viability at bit n. This includes n = 0.

H1 isolates the bounded fold simulation needed to check this certificate.
H2 is the open lower bound. It asks for a reader with the later guarantee
for which even the padded decision procedure fails at bit n. The padding
and its promise are retained exactly. An unpadded time bound would not suffice.

The reader model is adapted from the streaming reduction by @NotoriousPyro.
The padded linear-witness target is due to @Sy-Zhang.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2

open ComplexityTheory

/-- Simulate two equal-length blocks in polynomial time. The size guarantee
only concerns prefixes up to the end of the second block. -/
def H1 : Prop :=
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool)
    (out : List Bool → Bool),
    IsPolyTime init → IsPolyTime step → IsPolyTime out →
    (∀ (n : ℕ) (v : List Bool), v.length ≤ 2*n →
      (v.foldl (fun q b => step (q,b)) (init (List.replicate n false))).length ≤ 4*n+2) →
    ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
      ∀ x w : List Bool, w.length ≤ x.length →
        (R (x,w) = true ↔ w.length = x.length ∧
          out ((x ++ w).foldl (fun q b => step (q,b))
            (init (List.replicate x.length false))) = true)

/-- A fast answer from bit 2n onward, but no padded test at bit n. -/
def H2 : Prop :=
  ∃ eval : List Bool × List Bool → Bool, IsPolyTime eval ∧
    let viable := fun (n : ℕ) (v : List Bool) =>
      ∃ table : List Bool, table.length = 2^n ∧ table.take v.length = v ∧
        ∃ c : List Bool, c.length ≤ (n+1)^4 ∧ ∀ a : List Bool, a.length = n →
          eval (c,a) = (table[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false
    (∃ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool)
        (out : List Bool → Bool),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
      ∀ (n : ℕ) (v : List Bool), v.length ≤ 2^n →
        let q := v.foldl (fun s b => step (s,b)) (init (List.replicate n false))
        q.length ≤ 4*n+2 ∧ (2*n ≤ v.length → (out q = true ↔ viable n v))) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3*x.length ≤ t^4 →
        (test ((List.replicate t false, List.replicate (2^t) false),x) = true ↔
          viable x.length x)

lemma room (n : ℕ) : 2*n ≤ 2^n := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ k ih => rw [pow_succ _ (k+1)]; omega

lemma split_record (v : List Bool) (n : ℕ) :
    v.take (2*n) = v.take n ++ (v.drop n).take n := by
  rw [two_mul, List.take_add]

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4.H1 := by
  rintro simulate ⟨eval, _, ⟨init,step,out,ti,ts,to',scan⟩,hard⟩
  have bounded (n : ℕ) (v : List Bool) (h : v.length ≤ 2*n) :=
    (scan n v (h.trans (room n))).1
  obtain ⟨R, tR, check⟩ := simulate init step out ti ts to' bounded
  refine ⟨R, tR, ?_⟩
  rintro ⟨test,tt,decides⟩
  apply hard
  refine ⟨test,tt,?_⟩
  intro t ht x hx
  rw [decides t ht x hx]
  constructor
  · rintro ⟨w,hw,ok⟩
    obtain ⟨size,accept⟩ := (check x w hw).mp ok
    have len : (x ++ w).length = 2*x.length := by rw [List.length_append,size,two_mul]
    obtain ⟨v,full,pref,code⟩ :=
      ((scan x.length (x ++ w) (len.le.trans (room _))).2 len.ge).mp accept
    refine ⟨v,full,?_,code⟩
    have first := congrArg (List.take x.length) pref
    rw [List.take_take, min_eq_left (by rw [len]; omega),
      List.take_append_of_le_length le_rfl,List.take_length] at first
    exact first
  · rintro ⟨v,full,pref,code⟩
    let w := (v.drop x.length).take x.length
    have big : 2*x.length ≤ v.length := (room _).trans full.ge
    have size : w.length = x.length := by
      unfold w
      rw [List.length_take,List.length_drop,min_eq_left (by omega)]
    have len : (x ++ w).length = 2*x.length := by rw [List.length_append,size,two_mul]
    refine ⟨w,size.le,(check x w size.le).mpr ⟨size,?_⟩⟩
    apply ((scan x.length (x ++ w) (len.le.trans (room _))).2 len.ge).mpr
    exact ⟨v,full,by rw [len,split_record,pref],code⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2
