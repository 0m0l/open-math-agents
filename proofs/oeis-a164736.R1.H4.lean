import OMAReductions.R_oeis_a164736_R1
import Mathlib

-- Credit: @vavo
-- Project @tarnhold's digit counts onto the positive differences in
-- @ApolloLaboratory's classification (#229845), retaining the parity bit.
-- The six families then give a finite check on the phase of the initial state.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L2-L1097 (via LTS Wiki)
namespace NS1
abbrev qE:=Fin 9 → ℕ
def qA (c:qE) : ℕ :=
  c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7+c 8
def qO (n:ℕ) (c:qE) : Prop :=
  1 ≤ qA c ∧ 2*qA c ≤ n ∧ ¬ (qA c=1 ∧ c 0=1)
def qf (c:qE) : ℕ :=
  if 0 < c 0 then 1 else if 0 < c 1 then 2 else if 0 < c 2 then 3
  else if 0 < c 3 then 4 else if 0 < c 4 then 5 else if 0 < c 5 then 6
  else if 0 < c 6 then 7 else if 0 < c 7 then 8 else 9
def qV (c:qE) : ℕ :=
  if 0 < c 8 then 9 else if 0 < c 7 then 8 else if 0 < c 6 then 7
  else if 0 < c 5 then 6 else if 0 < c 4 then 5 else if 0 < c 3 then 4
  else if 0 < c 2 then 3 else if 0 < c 1 then 2 else 1
def qd (c:qE) : ℕ → ℕ
  | 0=>c 8+(if qf c=1 then 1 else 0) - (if qV c=9 then 1 else 0)
  | 1=>c 8+c 0+c 7+(if qf c=2 then 1 else 0) - (if qV c=8 then 1 else 0)
  | 2=>c 8+c 0+c 7+c 1+c 6+(if qf c=3 then 1 else 0) - (if qV c=7 then 1 else 0)
  | 3=>c 8+c 0+c 7+c 1+c 6+c 2+c 5+(if qf c=4 then 1 else 0) - (if qV c=6 then 1 else 0)
  | 4=>qA c+(if qf c=5 then 1 else 0) - (if qV c=5 then 1 else 0)
  | 5=>qA c+c 3+c 4+(if qf c=6 then 1 else 0) - (if qV c=4 then 1 else 0)
  | 6=>qA c+c 3+c 4+c 2+c 5+(if qf c=7 then 1 else 0) - (if qV c=3 then 1 else 0)
  | 7=>qA c+c 3+c 4+c 2+c 5+c 1+c 6+(if qf c=8 then 1 else 0) - (if qV c=2 then 1 else 0)
  | 8=>qA c+c 3+c 4+c 2+c 5+c 1+c 6+c 0+c 7+(if qf c=9 then 1 else 0) - (if qV c=1 then 1 else 0)
  | _=>0
def qU (n:ℕ) (c:qE) (u:ℕ) : ℕ :=
  n - qd c (u - 1)
def qK (A B : ℕ → ℕ) : ℕ → ℕ
  | 1=>max (min (A 0) (B 1)) (max (min (A 1) (B 2)) (max (min (A 2) (B 3))
          (max (min (A 3) (B 4)) (max (min (A 4) (B 5)) (max (min (A 5) (B 6))
          (max (min (A 6) (B 7)) (max (min (A 7) (B 8)) (min (A 8) (B 9)))))))))
  | 2=>max (min (A 0) (B 2)) (max (min (A 1) (B 3)) (max (min (A 2) (B 4))
          (max (min (A 3) (B 5)) (max (min (A 4) (B 6)) (max (min (A 5) (B 7))
          (max (min (A 6) (B 8)) (min (A 7) (B 9))))))))
  | 3=>max (min (A 0) (B 3)) (max (min (A 1) (B 4)) (max (min (A 2) (B 5))
          (max (min (A 3) (B 6)) (max (min (A 4) (B 7)) (max (min (A 5) (B 8))
          (min (A 6) (B 9)))))))
  | 4=>max (min (A 0) (B 4)) (max (min (A 1) (B 5)) (max (min (A 2) (B 6))
          (max (min (A 3) (B 7)) (max (min (A 4) (B 8)) (min (A 5) (B 9))))))
  | 5=>max (min (A 0) (B 5)) (max (min (A 1) (B 6)) (max (min (A 2) (B 7))
          (max (min (A 3) (B 8)) (min (A 4) (B 9)))))
  | 6=>max (min (A 0) (B 6)) (max (min (A 1) (B 7)) (max (min (A 2) (B 8))
          (min (A 3) (B 9))))
  | 7=>max (min (A 0) (B 7)) (max (min (A 1) (B 8)) (min (A 2) (B 9)))
  | 8=>max (min (A 0) (B 8)) (min (A 1) (B 9))
  | 9=>min (A 0) (B 9)
  | _=>0
def qB (n:ℕ) (c:qE) : qE :=
  fun i=>qK (qd c) (qU n c) (i.1+1) - qK (qd c) (qU n c) (i.1+2)
def qk (n:ℕ) (c:qE) : Prop :=
  (∀ i < 5,qO n ((qB n)^[i] c)) ∧
    (qB n)^[5] c=c ∧ qB n c ≠ c
private def qN (c:qE) : List ℕ :=
  List.replicate (c 8) 9 ++ List.replicate (c 7) 8 ++ List.replicate (c 6) 7 ++
  List.replicate (c 5) 6 ++ List.replicate (c 4) 5 ++ List.replicate (c 3) 4 ++
  List.replicate (c 2) 3 ++ List.replicate (c 1) 2 ++ List.replicate (c 0) 1
private lemma wD (c:qE) : (qN c).length=qA c:=by
  simp [qN,qA]
  omega
private lemma yX {c:qE} {x:ℕ} (hx : x ∈ qN c) : 1 ≤ x ∧ x ≤ 9:=by
  simp only [qN,List.mem_append,List.mem_replicate] at hx
  rcases hx with ((((((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) |
    ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
private lemma uJ (c:qE) (i : Fin 9) : (qN c).count (i.1+1)=c i:=by
  fin_cases i <;> simp [qN,List.count_append,List.count_replicate]
private lemma vx {c:qE} {a:ℕ} (ha : a=0 ∨ 10 ≤ a) :
    (qN c).count a=0:=by
  have h1 : 1 ≠ a:=by omega
  have h2 : 2 ≠ a:=by omega
  have h3 : 3 ≠ a:=by omega
  have h4 : 4 ≠ a:=by omega
  have h5 : 5 ≠ a:=by omega
  have h6 : 6 ≠ a:=by omega
  have h7 : 7 ≠ a:=by omega
  have h8 : 8 ≠ a:=by omega
  have h9 : 9 ≠ a:=by omega
  simp [qN,List.count_append,List.count_replicate,h1,h2,h3,h4,h5,h6,h7,h8,h9]
private lemma qw (m v : ℕ) : (List.replicate m v).Pairwise (· ≥ ·):=by
  induction m with
  | zero=>simp
  | succ m ih =>
    rw [List.replicate_succ,List.pairwise_cons]
    exact ⟨fun _ hy=>by rw [(List.mem_replicate.1 hy).2],ih⟩
private lemma zU {l₁ l₂ : List ℕ} {b:ℕ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (hb₁ : ∀ x ∈ l₁,b ≤ x) (hb₂ : ∀ y ∈ l₂,y ≤ b) :
    (l₁ ++ l₂).Pairwise (· ≥ ·) :=
  List.pairwise_append.2 ⟨h₁,h₂,fun _ hx _ hy=>le_trans (hb₂ _ hy) (hb₁ _ hx)⟩
private lemma u7 (c:qE) : (qN c).Pairwise (· ≥ ·):=by
  unfold qN
  refine zU ?_ (qw _ _) ?_
    (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=1)
  · refine zU ?_ (qw _ _) ?_
      (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=2)
    · refine zU ?_ (qw _ _) ?_
        (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=3)
      · refine zU ?_ (qw _ _) ?_
          (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=4)
        · refine zU ?_ (qw _ _) ?_
            (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=5)
          · refine zU ?_ (qw _ _) ?_
              (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=6)
            · refine zU ?_ (qw _ _) ?_
                (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=7)
              · refine zU (qw _ _) (qw _ _)
                  (fun _ h=>by rw [(List.mem_replicate.1 h).2];omega)
                  (fun _ h=>by rw [(List.mem_replicate.1 h).2]) (b:=8)
              · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
                rcases hx with (⟨_,rfl⟩ | ⟨_,rfl⟩) <;> omega
            · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
              rcases hx with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
          · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
            rcases hx with (((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
        · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
          rcases hx with ((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
      · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
        rcases hx with (((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
    · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
      rcases hx with ((((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
  · intro x hx;simp only [List.mem_append,List.mem_replicate] at hx
    rcases hx with (((((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> omega
private lemma kN (c:qE) :
    (qN c).reverse =
      (((((((List.replicate (c 0) 1 ++ List.replicate (c 1) 2) ++ List.replicate (c 2) 3) ++
      List.replicate (c 3) 4) ++ List.replicate (c 4) 5) ++ List.replicate (c 5) 6) ++
      List.replicate (c 6) 7) ++ List.replicate (c 7) 8) ++ List.replicate (c 8) 9:=by
  simp [qN,List.reverse_append,List.reverse_replicate,List.append_assoc]
private lemma ya {c:qE} (hc : 1 ≤ qA c) :
    ∃ t,qN c=qV c :: t:=by
  unfold qN qV
  by_cases h8 : 0 < c 8
  · obtain ⟨k,hk⟩ : ∃ k,c 8=k+1:=⟨c 8 - 1,by omega⟩
    rw [if_pos h8];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc8 : c 8=0:=by omega
  rw [if_neg h8,hc8,List.replicate_zero,List.nil_append]
  by_cases h7 : 0 < c 7
  · obtain ⟨k,hk⟩ : ∃ k,c 7=k+1:=⟨c 7 - 1,by omega⟩
    rw [if_pos h7];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc7 : c 7=0:=by omega
  rw [if_neg h7,hc7,List.replicate_zero,List.nil_append]
  by_cases h6 : 0 < c 6
  · obtain ⟨k,hk⟩ : ∃ k,c 6=k+1:=⟨c 6 - 1,by omega⟩
    rw [if_pos h6];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc6 : c 6=0:=by omega
  rw [if_neg h6,hc6,List.replicate_zero,List.nil_append]
  by_cases h5 : 0 < c 5
  · obtain ⟨k,hk⟩ : ∃ k,c 5=k+1:=⟨c 5 - 1,by omega⟩
    rw [if_pos h5];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc5 : c 5=0:=by omega
  rw [if_neg h5,hc5,List.replicate_zero,List.nil_append]
  by_cases h4 : 0 < c 4
  · obtain ⟨k,hk⟩ : ∃ k,c 4=k+1:=⟨c 4 - 1,by omega⟩
    rw [if_pos h4];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc4 : c 4=0:=by omega
  rw [if_neg h4,hc4,List.replicate_zero,List.nil_append]
  by_cases h3 : 0 < c 3
  · obtain ⟨k,hk⟩ : ∃ k,c 3=k+1:=⟨c 3 - 1,by omega⟩
    rw [if_pos h3];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc3 : c 3=0:=by omega
  rw [if_neg h3,hc3,List.replicate_zero,List.nil_append]
  by_cases h2 : 0 < c 2
  · obtain ⟨k,hk⟩ : ∃ k,c 2=k+1:=⟨c 2 - 1,by omega⟩
    rw [if_pos h2];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc2 : c 2=0:=by omega
  rw [if_neg h2,hc2,List.replicate_zero,List.nil_append]
  by_cases h1 : 0 < c 1
  · obtain ⟨k,hk⟩ : ∃ k,c 1=k+1:=⟨c 1 - 1,by omega⟩
    rw [if_pos h1];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc1 : c 1=0:=by omega
  rw [if_neg h1,hc1,List.replicate_zero,List.nil_append]
  have h0 : 0 < c 0:=by unfold qA at hc;omega
  obtain ⟨k,hk⟩ : ∃ k,c 0=k+1:=⟨c 0 - 1,by omega⟩
  rw [hk,List.replicate_succ]
  exact ⟨_,rfl⟩
private lemma zj {c:qE} (hc : 1 ≤ qA c) :
    ∃ r,(qN c).reverse=qf c :: r:=by
  rw [kN]
  unfold qf
  by_cases h0 : 0 < c 0
  · obtain ⟨k,hk⟩ : ∃ k,c 0=k+1:=⟨c 0 - 1,by omega⟩
    rw [if_pos h0];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc0 : c 0=0:=by omega
  rw [if_neg h0,hc0,List.replicate_zero,List.nil_append]
  by_cases h1 : 0 < c 1
  · obtain ⟨k,hk⟩ : ∃ k,c 1=k+1:=⟨c 1 - 1,by omega⟩
    rw [if_pos h1];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc1 : c 1=0:=by omega
  rw [if_neg h1,hc1,List.replicate_zero,List.nil_append]
  by_cases h2 : 0 < c 2
  · obtain ⟨k,hk⟩ : ∃ k,c 2=k+1:=⟨c 2 - 1,by omega⟩
    rw [if_pos h2];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc2 : c 2=0:=by omega
  rw [if_neg h2,hc2,List.replicate_zero,List.nil_append]
  by_cases h3 : 0 < c 3
  · obtain ⟨k,hk⟩ : ∃ k,c 3=k+1:=⟨c 3 - 1,by omega⟩
    rw [if_pos h3];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc3 : c 3=0:=by omega
  rw [if_neg h3,hc3,List.replicate_zero,List.nil_append]
  by_cases h4 : 0 < c 4
  · obtain ⟨k,hk⟩ : ∃ k,c 4=k+1:=⟨c 4 - 1,by omega⟩
    rw [if_pos h4];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc4 : c 4=0:=by omega
  rw [if_neg h4,hc4,List.replicate_zero,List.nil_append]
  by_cases h5 : 0 < c 5
  · obtain ⟨k,hk⟩ : ∃ k,c 5=k+1:=⟨c 5 - 1,by omega⟩
    rw [if_pos h5];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc5 : c 5=0:=by omega
  rw [if_neg h5,hc5,List.replicate_zero,List.nil_append]
  by_cases h6 : 0 < c 6
  · obtain ⟨k,hk⟩ : ∃ k,c 6=k+1:=⟨c 6 - 1,by omega⟩
    rw [if_pos h6];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc6 : c 6=0:=by omega
  rw [if_neg h6,hc6,List.replicate_zero,List.nil_append]
  by_cases h7 : 0 < c 7
  · obtain ⟨k,hk⟩ : ∃ k,c 7=k+1:=⟨c 7 - 1,by omega⟩
    rw [if_pos h7];simp only [hk,List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
  have hc7 : c 7=0:=by omega
  rw [if_neg h7,hc7,List.replicate_zero,List.nil_append]
  have h8 : 0 < c 8:=by unfold qA at hc;omega
  obtain ⟨k,hk⟩ : ∃ k,c 8=k+1:=⟨c 8 - 1,by omega⟩
  rw [hk,List.replicate_succ]
  exact ⟨_,rfl⟩
private lemma un {c:qE} (hc : 1 ≤ qA c) : 1 ≤ qV c ∧ qV c ≤ 9:=by
  obtain ⟨t,ht⟩:=ya hc
  have hm : qV c ∈ qN c:=by rw [ht];exact List.mem_cons_self
  exact yX hm
private lemma vN {c:qE} (hc : 1 ≤ qA c) : 1 ≤ qf c ∧ qf c ≤ 9:=by
  obtain ⟨r,hr⟩:=zj hc
  have hm : qf c ∈ (qN c).reverse:=by rw [hr];exact List.mem_cons_self
  exact yX (List.mem_reverse.1 hm)
private lemma kH : Nat.ofDigits 10 ([] : List ℕ)=0:=rfl
private lemma zM (a:ℕ) (t : List ℕ) :
    Nat.ofDigits 10 (a :: t)=a+10*Nat.ofDigits 10 t:=rfl
private lemma vK (l₁ l₂ : List ℕ) :
    Nat.ofDigits 10 (l₁ ++ l₂)=Nat.ofDigits 10 l₁ + 10 ^ l₁.length*Nat.ofDigits 10 l₂:=by
  induction l₁ with
  | nil=>simp
  | cons a t ih =>
    simp only [List.cons_append,List.length_cons,zM,ih,pow_succ']
    ring
private lemma u0 {l : List ℕ} (hl : ∀ d ∈ l,d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length:=by
  induction l with
  | nil=>simp
  | cons a t ih =>
    have ha : a < 10:=hl a List.mem_cons_self
    have ht : Nat.ofDigits 10 t < 10 ^ t.length:=ih (fun d hd=>hl d (List.mem_cons_of_mem _ hd))
    rw [zM,List.length_cons,pow_succ']
    omega
private lemma u5 {l : List ℕ} (hne : l ≠ []) (hlast : l.getLast hne ≠ 0) :
    10 ^ (l.length - 1) ≤ Nat.ofDigits 10 l:=by
  induction l with
  | nil=>exact absurd rfl hne
  | cons a t ih =>
    rcases t with _ | ⟨b,u⟩
    · rw [List.length_singleton,Nat.sub_self,pow_zero,zM,kH]
      simp only [List.getLast_singleton] at hlast
      omega
    · have hne' : b :: u ≠ []:=List.cons_ne_nil b u
      have hlast' : (b :: u).getLast hne' ≠ 0:=by
        rwa [List.getLast_cons hne'] at hlast
      have iht:=ih hne' hlast'
      simp only [List.length_cons,Nat.add_sub_cancel,pow_succ',zM] at iht ⊢
      omega
private lemma jZ {l₁ l₂ : List ℕ} (hne : l₂ ≠ []) (h : l₁ ++ l₂ ≠ []) :
    (l₁ ++ l₂).getLast h=l₂.getLast hne:=by
  induction l₁ with
  | nil=>rfl
  | cons a t ih =>
    have htl : t ++ l₂ ≠ []:=by simp [hne]
    exact (List.getLast_cons htl).trans (ih htl)
private lemma vC (a:ℕ) (t : List ℕ) (d:ℕ) : (a :: t).getD 0 d=a:=rfl
private lemma getD_cons_succ (a:ℕ) (t : List ℕ) (j d : ℕ) : (a :: t).getD (j+1) d=t.getD j d:=rfl
private lemma vk {l : List ℕ} {j:ℕ} (hj : j < l.length) : l.getD j 0 ∈ l:=by
  induction l generalizing j with
  | nil=>simp at hj
  | cons a t ih =>
    cases j with
    | zero=>exact List.mem_cons_self
    | succ j=>exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ hj))
private lemma getD_eq_default {l : List ℕ} {j d : ℕ} (hj : l.length ≤ j) : l.getD j d=d:=by
  induction l generalizing j with
  | nil=>rfl
  | cons a t ih =>
    cases j with
    | zero=>simp at hj
    | succ j=>exact ih (Nat.le_of_succ_le_succ hj)
private lemma vl {l₁ l₂ : List ℕ} {j d : ℕ} (hj : j < l₁.length) :
    (l₁ ++ l₂).getD j d=l₁.getD j d:=by
  induction l₁ generalizing j with
  | nil=>simp at hj
  | cons a t ih =>
    cases j with
    | zero=>rfl
    | succ j=>exact ih (Nat.lt_of_succ_lt_succ hj)
private lemma vP {l₁ l₂ : List ℕ} {j d : ℕ} (hj : l₁.length ≤ j) :
    (l₁ ++ l₂).getD j d=l₂.getD (j - l₁.length) d:=by
  induction l₁ generalizing j with
  | nil=>simp
  | cons a t ih =>
    cases j with
    | zero=>simp at hj
    | succ j =>
      simp only [List.cons_append,List.length_cons,getD_cons_succ,Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ hj)
private lemma wy {l : List ℕ} {j d : ℕ} (hj : j < l.length) :
    l.reverse.getD j d=l.getD (l.length - 1 - j) d:=by
  induction l generalizing j with
  | nil=>simp at hj
  | cons a t ih =>
    simp only [List.length_cons] at hj
    simp only [List.reverse_cons,List.length_cons]
    by_cases hjt : j < t.length
    · rw [vl (by simpa using hjt),ih hjt]
      have hpos : t.length - j=(t.length - 1 - j)+1:=by omega
      rw [show t.length+1 - 1 - j=t.length - j by omega,hpos,getD_cons_succ]
    · have hjeq : j=t.length:=by omega
      subst hjeq
      rw [vP (by simp),List.length_reverse,Nat.sub_self,vC]
      simp
private lemma wH (l : List ℕ) :
    Nat.ofDigits 10 l = ∑ j ∈ Finset.range l.length,l.getD j 0*10 ^ j:=by
  induction l with
  | nil=>simp
  | cons a t ih =>
    rw [List.length_cons,Finset.sum_range_succ',zM,ih]
    simp only [vC,getD_cons_succ,pow_zero,mul_one]
    have hmul : ∑ k ∈ Finset.range t.length,t.getD k 0*10 ^ (k+1) =
        10 * ∑ k ∈ Finset.range t.length,t.getD k 0*10 ^ k:=by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [pow_succ']
      ring
    rw [hmul]
    omega
private def wS : List ℕ → List ℕ
  | []=>[]
  | x :: xs=>(x+1) :: xs
private def wh : List ℕ → List ℕ
  | []=>[]
  | x :: xs=>(x - 1) :: xs
private lemma jX (l : List ℕ) : (wS l).length=l.length:=by
  cases l <;> rfl
private lemma kG (l : List ℕ) : (wh l).length=l.length:=by
  cases l <;> rfl
private lemma jQ {l : List ℕ} (hl : ∀ d ∈ l,d ≤ 9) :
    ((Nat.ofDigits 10 (l.map (9 - ·)) : ℕ) : ℤ) =
      (10:ℤ) ^ l.length - 1 - ((Nat.ofDigits 10 l : ℕ) : ℤ):=by
  induction l with
  | nil=>simp
  | cons a t ih =>
    have ha : a ≤ 9:=hl a List.mem_cons_self
    have iht:=ih (fun d hd=>hl d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons,List.length_cons,zM,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,iht,pow_succ']
    have hsub : ((9 - a : ℕ) : ℤ)=9 - (a:ℤ):=by omega
    rw [hsub]
    ring
private lemma vu (z:ℕ) :
    ((Nat.ofDigits 10 (List.replicate z 9) : ℕ) : ℤ)=(10:ℤ) ^ z - 1:=by
  induction z with
  | zero=>simp
  | succ z ih =>
    simp only [List.replicate_succ,zM,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,ih,pow_succ']
    ring
private def zS (n:ℕ) (c:qE) : ℕ :=
  ∑ j ∈ Finset.range (qN c).length,
    (qN c).getD j 0*(10 ^ (n - 1 - j) - 10 ^ j)
private def yF (n:ℕ) (c:qE) : List ℕ :=
  wS ((qN c).map (9 - ·)) ++
    List.replicate (n - 2*(qN c).length) 9 ++
    wh (qN c).reverse
private lemma j3 {n:ℕ} {c:qE}
    (hc1 : 1 ≤ qA c) (hc2 : 2*qA c ≤ n) :
    Nat.ofDigits 10 (yF n c)=zS n c:=by
  suffices hZ : ((Nat.ofDigits 10 (yF n c) : ℕ) : ℤ)=(zS n c : ℤ) from
    Nat.cast_injective hZ
  have hL : (qN c).length=qA c:=wD c
  obtain ⟨t,ht⟩:=ya hc1
  obtain ⟨r,hr⟩:=zj hc1
  have hm1 : 1 ≤ qf c:=(vN hc1).1
  have hinc : ((Nat.ofDigits 10 (wS ((qN c).map (9 - ·))) : ℕ) : ℤ) =
      (10:ℤ) ^ (qN c).length - ((Nat.ofDigits 10 (qN c) : ℕ) : ℤ):=by
    have hmap : (qN c).map (9 - ·)=(9 - qV c) :: t.map (9 - ·):=by rw [ht];rfl
    have hstep : Nat.ofDigits 10 (wS ((qN c).map (9 - ·))) =
        Nat.ofDigits 10 ((qN c).map (9 - ·))+1:=by
      rw [hmap,wS,zM,zM]
      omega
    rw [hstep,Nat.cast_add,Nat.cast_one,
      jQ (fun d hd=>(yX hd).2)]
    ring
  have hdec : ((Nat.ofDigits 10 (wh (qN c).reverse) : ℕ) : ℤ) =
      ((Nat.ofDigits 10 (qN c).reverse : ℕ) : ℤ) - 1:=by
    rw [hr,wh,zM,zM]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have hlen1 : (wS ((qN c).map (9 - ·))).length=(qN c).length:=by
    simp [jX]
  have hlen2 : (wS ((qN c).map (9 - ·)) ++
      List.replicate (n - 2*(qN c).length) 9).length=n - (qN c).length:=by
    simp only [List.length_append,hlen1,List.length_replicate]
    omega
  have hpow : (10:ℤ) ^ (qN c).length*(10:ℤ) ^ (n - 2*(qN c).length) =
      (10:ℤ) ^ (n - (qN c).length):=by
    rw [← pow_add]
    congr 1
    omega
  have hcomb : ((Nat.ofDigits 10 (yF n c) : ℕ) : ℤ) =
      (10:ℤ) ^ (n - (qN c).length)*((Nat.ofDigits 10 (qN c).reverse : ℕ) : ℤ) -
        ((Nat.ofDigits 10 (qN c) : ℕ) : ℤ):=by
    unfold yF
    rw [vK,vK,hlen2,hlen1]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [hinc,vu,hdec]
    calc (10:ℤ) ^ (qN c).length - ((Nat.ofDigits 10 (qN c) : ℕ) : ℤ) +
          (10:ℤ) ^ (qN c).length*((10:ℤ) ^ (n - 2*(qN c).length) - 1) +
          (10:ℤ) ^ (n - (qN c).length)*(((Nat.ofDigits 10 (qN c).reverse : ℕ) : ℤ) - 1)
        = (10:ℤ) ^ (qN c).length*(10:ℤ) ^ (n - 2*(qN c).length) -
            ((Nat.ofDigits 10 (qN c) : ℕ) : ℤ) +
            (10:ℤ) ^ (n - (qN c).length)*(((Nat.ofDigits 10 (qN c).reverse : ℕ) : ℤ) - 1):=by
          ring
      _=(10:ℤ) ^ (n - (qN c).length)*((Nat.ofDigits 10 (qN c).reverse : ℕ) : ℤ) -
            ((Nat.ofDigits 10 (qN c) : ℕ) : ℤ):=by
          rw [hpow];ring
  rw [hcomb,wH (qN c).reverse,List.length_reverse,
    ← Finset.sum_range_reflect,wH (qN c)]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold zS
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj=>?_
  have hjlt : j < (qN c).length:=Finset.mem_range.1 hj
  have hrev : (qN c).reverse.getD ((qN c).length - 1 - j) 0=(qN c).getD j 0:=by
    rw [wy (by omega)]
    congr 1
    omega
  have hexp : n - (qN c).length+((qN c).length - 1 - j)=n - 1 - j:=by omega
  have hle : 10 ^ j ≤ 10 ^ (n - 1 - j):=Nat.pow_le_pow_right (by omega) (by omega)
  rw [hrev,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  calc (10:ℤ) ^ (n - (qN c).length) *
        (((qN c).getD j 0 : ℤ)*(10:ℤ) ^ ((qN c).length - 1 - j)) -
        ((qN c).getD j 0 : ℤ)*(10:ℤ) ^ j
      = ((qN c).getD j 0 : ℤ) *
          ((10:ℤ) ^ (n - (qN c).length)*(10:ℤ) ^ ((qN c).length - 1 - j)) -
          ((qN c).getD j 0 : ℤ)*(10:ℤ) ^ j:=by ring
    _=((qN c).getD j 0 : ℤ)*((10:ℤ) ^ (n - 1 - j) - (10:ℤ) ^ j):=by
        rw [← pow_add,hexp];ring
private lemma uR {n:ℕ} {c:qE} (hc2 : 2*qA c ≤ n) :
    (yF n c).length=n:=by
  have hL : (qN c).length=qA c:=wD c
  simp only [yF,List.length_append,jX,List.length_map,
    List.length_replicate,kG,List.length_reverse]
  omega
private lemma jy {n:ℕ} {c:qE} (hv : qO n c) :
    Nat.digits 10 (zS n c)=yF n c:=by
  rcases hv with ⟨hc1,hc2,hc3⟩
  rw [← j3 hc1 hc2]
  refine Nat.digits_ofDigits 10 (by omega) (yF n c) ?_ ?_
  · intro d hd
    simp only [yF,List.mem_append,List.mem_replicate] at hd
    rcases hd with ((hd | ⟨_,rfl⟩) | hd)
    · obtain ⟨t,ht⟩:=ya hc1
      have hdm : 1 ≤ qV c:=(un hc1).1
      rw [ht,List.map_cons,wS] at hd
      rcases List.mem_cons.1 hd with rfl | hd'
      · omega
      · obtain ⟨y,_,rfl⟩:=List.mem_map.1 hd'
        omega
    · omega
    · obtain ⟨r,hr⟩:=zj hc1
      have hdm : qf c ≤ 9:=(vN hc1).2
      rw [hr,wh] at hd
      rcases List.mem_cons.1 hd with rfl | hd'
      · omega
      · have hmem : d ∈ (qN c).reverse:=hr ▸ List.mem_cons_of_mem _ hd'
        have:=(yX (List.mem_reverse.1 hmem)).2
        omega
  · intro hne
    obtain ⟨r,hr⟩:=zj hc1
    have hdec_eq : wh (qN c).reverse=(qf c - 1) :: r:=by rw [hr];rfl
    have hdec_ne : wh (qN c).reverse ≠ []:=by rw [hdec_eq];exact List.cons_ne_nil _ _
    dsimp only [yF] at hne ⊢
    rw [jZ hdec_ne]
    simp only [hdec_eq]
    rcases r with _ | ⟨b,u⟩
    · simp only [List.getLast_singleton]
      have hlen1 : qA c=1:=by
        have:=congrArg List.length hr
        simp only [List.length_reverse,wD,List.length_singleton] at this
        exact this
      have hc0_le : c 0 ≤ qA c:=by unfold qA;omega
      have hc0 : c 0=0:=by omega
      have hdmin_ne : qf c ≠ 1:=by
        intro h1
        have hm : 1 ∈ qN c:=by
          have hmem_rev : qf c ∈ (qN c).reverse:=by rw [hr];exact List.mem_cons_self
          rw [h1] at hmem_rev
          exact List.mem_reverse.1 hmem_rev
        have hpos : 0 < (qN c).count 1:=List.count_pos_iff.2 hm
        have hc0':=uJ c 0
        simp only [Fin.val_zero,zero_add] at hc0'
        omega
      have hdmin_ge : 1 ≤ qf c:=(vN hc1).1
      omega
    · have hbu : b :: u ≠ []:=List.cons_ne_nil b u
      rw [List.getLast_cons hbu]
      have hm : (b :: u).getLast hbu ∈ (qN c).reverse :=
        hr ▸ List.mem_cons_of_mem _ (List.getLast_mem hbu)
      have:=(yX (List.mem_reverse.1 hm)).1
      omega
private lemma zT {n:ℕ} {c:qE} (hv : qO n c) :
    (Nat.digits 10 (zS n c)).length=n:=by
  rw [jy hv,uR hv.2.1]
private lemma ka {n:ℕ} {c:qE} (hv : qO n c) :
    zS n c < 10 ^ n:=by
  calc zS n c
      = Nat.ofDigits 10 (Nat.digits 10 (zS n c)) :=
        (Nat.ofDigits_digits 10 (zS n c)).symm
    _ < 10 ^ (Nat.digits 10 (zS n c)).length :=
        u0 fun d hmem=>Nat.digits_lt_base (by omega) hmem
    _=10 ^ n:=by rw [zT hv]
private def ds (x:ℕ) : List ℕ :=
  (Nat.digits 10 x).mergeSort fun a b=>decide (a ≤ b)
private def zf (n:ℕ) (s : List ℕ) : List ℕ :=
  (List.range (n / 2)).map fun j=>s.getD (n - 1 - j) 0 - s.getD j 0
private def phi (n x : ℕ) : qE :=
  fun i=>(zf n (ds x)).count (i.1+1)
private lemma u9 (x:ℕ) : (ds x).Perm (Nat.digits 10 x) :=
  List.mergeSort_perm _ _
private lemma vg (x:ℕ) : (ds x).length=(Nat.digits 10 x).length :=
  (u9 x).length_eq
private lemma wQ (x:ℕ) : (ds x).Pairwise (· ≤ ·):=by
  have hp:=List.pairwise_mergeSort (le:=fun a b : ℕ=>decide (a ≤ b))
    (fun a b c h1 h2=>by simp only [decide_eq_true_eq] at h1 h2 ⊢;omega)
    (fun a b=>by simp only [Bool.or_eq_true,decide_eq_true_eq];omega)
    (Nat.digits 10 x)
  exact hp.imp fun h=>of_decide_eq_true h
private lemma uf {x d : ℕ} (hd : d ∈ ds x) : d < 10 :=
  Nat.digits_lt_base (by omega) ((u9 x).subset hd)
private lemma vA (x:ℕ) :
    ((Nat.digits 10 x).mergeSort fun a b=>decide (b ≤ a))=(ds x).reverse:=by
  have hp1_raw:=List.pairwise_mergeSort (le:=fun a b : ℕ=>decide (b ≤ a))
    (fun a b c h1 h2=>by simp only [decide_eq_true_eq] at h1 h2 ⊢;omega)
    (fun a b=>by simp only [Bool.or_eq_true,decide_eq_true_eq];omega)
    (Nat.digits 10 x)
  have hp1 : List.Pairwise (fun a b=>b ≤ a)
      ((Nat.digits 10 x).mergeSort fun a b=>decide (b ≤ a)) :=
    hp1_raw.imp fun h=>of_decide_eq_true h
  have hp2 : List.Pairwise (fun a b=>b ≤ a) (ds x).reverse :=
    List.pairwise_reverse.2 (wQ x)
  have hperm : ((Nat.digits 10 x).mergeSort fun a b=>decide (b ≤ a)).Perm (ds x).reverse :=
    (List.mergeSort_perm _ _).trans ((u9 x).symm.trans (List.reverse_perm _).symm)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h2 h1) hp1 hp2 hperm
private lemma wY {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < s.length) : s.getD i 0 ≤ s.getD j 0:=by
  induction s generalizing i j with
  | nil=>simp at hj
  | cons a t ih =>
    rcases List.pairwise_cons.1 hs with ⟨ha,ht⟩
    cases i with
    | zero =>
      cases j with
      | zero=>omega
      | succ j=>exact ha _ (vk (Nat.lt_of_succ_lt_succ hj))
    | succ i =>
      cases j with
      | zero=>omega
      | succ j=>exact ih ht (by omega) (Nat.lt_of_succ_lt_succ hj)
private lemma kK (n:ℕ) (f : ℕ → ℤ)
    (hmid : ∀ i < n,n - 1 - i=i → f i=0) :
    ∑ i ∈ Finset.range n,f i = ∑ j ∈ Finset.range (n / 2),(f j+f (n - 1 - j)):=by
  rcases Nat.even_or_odd' n with ⟨m,rfl | rfl⟩
  · have hdiv : 2*m / 2=m:=by omega
    rw [hdiv,show 2*m=m+m by omega,Finset.sum_range_add,
      ← Finset.sum_range_reflect (fun i=>f (m+i)) m,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj=>?_
    have hjlt : j < m:=Finset.mem_range.1 hj
    congr 2
    omega
  · have hdiv : (2*m+1) / 2=m:=by omega
    rw [hdiv,show 2*m+1=(m+1)+m by omega,Finset.sum_range_add,
      Finset.sum_range_succ,hmid m (by omega) (by omega),add_zero,
      ← Finset.sum_range_reflect (fun i=>f (m+1+i)) m,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj=>?_
    have hjlt : j < m:=Finset.mem_range.1 hj
    congr 2
    omega
private lemma w2 {s : List ℕ} {n:ℕ}
    (hlen : s.length=n) (hs : s.Pairwise (· ≤ ·)) :
    Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse =
      ∑ j ∈ Finset.range (n / 2),(s.getD (n - 1 - j) 0 - s.getD j 0)*(10 ^ (n - 1 - j) - 10 ^ j):=by
  let f : ℕ → ℤ:=fun i=>((s.getD i 0 : ℤ) - (s.getD (n - 1 - i) 0 : ℤ))*(10:ℤ) ^ i
  have hdiffZ : ((Nat.ofDigits 10 s : ℕ) : ℤ) - ((Nat.ofDigits 10 s.reverse : ℕ) : ℤ) =
      ∑ i ∈ Finset.range n,f i:=by
    rw [wH s,wH s.reverse,List.length_reverse,hlen]
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi=>?_
    have hilt : i < s.length:=hlen ▸ Finset.mem_range.1 hi
    rw [wy hilt,hlen]
    ring
  have hpair : ∑ i ∈ Finset.range n,f i =
      ∑ j ∈ Finset.range (n / 2),
        (((s.getD (n - 1 - j) 0 - s.getD j 0 : ℕ) : ℤ) *
          (((10 ^ (n - 1 - j) - 10 ^ j : ℕ) : ℤ))):=by
    rw [kK n f (by intro i _ hi;simp only [f,hi,sub_self,zero_mul])]
    refine Finset.sum_congr rfl fun j hj=>?_
    have hjlt : j < n / 2:=Finset.mem_range.1 hj
    have hsle : s.getD j 0 ≤ s.getD (n - 1 - j) 0 :=
      wY hs (by omega) (by omega)
    have hple : 10 ^ j ≤ 10 ^ (n - 1 - j):=Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hsle,Nat.cast_sub hple,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    simp only [f,show n - 1 - (n - 1 - j)=j by omega]
    ring
  have hcomb : ((Nat.ofDigits 10 s : ℕ) : ℤ) - ((Nat.ofDigits 10 s.reverse : ℕ) : ℤ) =
      ((∑ j ∈ Finset.range (n / 2),
        (s.getD (n - 1 - j) 0 - s.getD j 0)*(10 ^ (n - 1 - j) - 10 ^ j) : ℕ) : ℤ):=by
    rw [hdiffZ,hpair,Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _=>(Nat.cast_mul _ _).symm
  have hle_rev : Nat.ofDigits 10 s.reverse ≤ Nat.ofDigits 10 s:=by omega
  have hZ : ((Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse : ℕ) : ℤ) =
      ((∑ j ∈ Finset.range (n / 2),
        (s.getD (n - 1 - j) 0 - s.getD j 0)*(10 ^ (n - 1 - j) - 10 ^ j) : ℕ) : ℤ):=by
    rw [Nat.cast_sub hle_rev,hcomb]
  exact Nat.cast_injective hZ
private lemma j7 {m:ℕ} {g : ℕ → ℕ}
    (hg : ∀ i j,i ≤ j → j < m → g j ≤ g i) :
    ((List.range m).map g).Pairwise (· ≥ ·):=by
  induction m with
  | zero=>simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,List.pairwise_append]
    refine ⟨ih (fun i j hij hjm=>hg i j hij (by omega)),List.pairwise_singleton _ _,?_⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩:=List.mem_map.1 hx
    rw [List.mem_singleton.1 hy]
    exact hg i m (by have:=List.mem_range.1 hi;omega) (by omega)
private lemma w8 {m:ℕ} (g : ℕ → ℕ) {j:ℕ} (hj : j < m) :
    ((List.range m).map g).getD j 0=g j:=by
  induction m with
  | zero=>simp at hj
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.map_singleton]
    by_cases hjm : j < m
    · rw [vl (by simpa using hjm),ih hjm]
    · have hjeq : j=m:=by omega
      subst hjeq
      rw [vP (by simp),List.length_map,List.length_range,Nat.sub_self]
      rfl
private lemma yo (n:ℕ) (s : List ℕ) : (zf n s).length=n / 2:=by
  simp [zf]
private lemma yw {n:ℕ} {s : List ℕ} (hlen : s.length=n) (hs : s.Pairwise (· ≤ ·)) :
    (zf n s).Pairwise (· ≥ ·):=by
  unfold zf
  refine j7 fun i j hij hjm=>?_
  have h1 : s.getD i 0 ≤ s.getD j 0:=wY hs hij (by omega)
  have h2 : s.getD (n - 1 - j) 0 ≤ s.getD (n - 1 - i) 0 :=
    wY hs (by omega) (by omega)
  omega
private lemma wn {n:ℕ} {s : List ℕ} (hlt : ∀ x ∈ s,x < 10)
    {d:ℕ} (hd : d ∈ zf n s) : d ≤ 9:=by
  obtain ⟨j,_,rfl⟩:=List.mem_map.1 hd
  by_cases hj : n - 1 - j < s.length
  · have:=hlt _ (vk hj)
    omega
  · rw [getD_eq_default (by omega)]
    omega
private lemma kW {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.range l.length,l.getD j 0*w j =
      ∑ j ∈ Finset.range (l.filter (fun x=>decide (0 < x))).length,
        (l.filter (fun x=>decide (0 < x))).getD j 0*w j:=by
  induction l generalizing w with
  | nil=>simp
  | cons a t ih =>
    rcases List.pairwise_cons.1 hl with ⟨ha,ht⟩
    by_cases h0 : 0 < a
    · have hfilt : (a :: t).filter (fun x=>decide (0 < x)) =
          a :: t.filter (fun x=>decide (0 < x)):=by
        simp [h0]
      rw [hfilt,List.length_cons,List.length_cons,Finset.sum_range_succ',Finset.sum_range_succ']
      simp only [vC,getD_cons_succ]
      rw [ih ht (fun k=>w (k+1))]
    · have hfilt : (a :: t).filter (fun x=>decide (0 < x))=[]:=by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.1 hx with rfl | hxt
        · omega
        · have:=ha x hxt;omega
      rw [hfilt,List.length_nil,Finset.range_zero,Finset.sum_empty]
      refine Finset.sum_eq_zero fun j hj=>?_
      have hmem:=vk (Finset.mem_range.1 hj)
      have hz : (a :: t).getD j 0=0:=by
        rcases List.mem_cons.1 hmem with h | h
        · omega
        · have:=ha _ h;omega
      rw [hz,zero_mul]
private lemma uU {l : List ℕ} {a:ℕ} (ha : 0 < a) :
    (l.filter (fun x=>decide (0 < x))).count a=l.count a:=by
  induction l with
  | nil=>rfl
  | cons x xs ih =>
    by_cases hx : 0 < x
    · simp [hx,List.count_cons,ih]
    · have hne : x ≠ a:=by omega
      simp [hx,hne,ih]
private lemma y7 {n x : ℕ} (hx : (Nat.digits 10 x).length=n) :
    (zf n (ds x)).filter (fun d=>decide (0 < d))=qN (phi n x):=by
  have hp1 : ((zf n (ds x)).filter (fun d=>decide (0 < d))).Pairwise (· ≥ ·) :=
    (yw (by rw [vg,hx]) (wQ x)).filter _
  have hp2 : (qN (phi n x)).Pairwise (· ≥ ·):=u7 (phi n x)
  have hperm : ((zf n (ds x)).filter (fun d=>decide (0 < d))).Perm (qN (phi n x)):=by
    rw [List.perm_iff_count]
    intro a
    by_cases ha0 : a=0
    · subst ha0
      rw [vx (Or.inl rfl),List.count_eq_zero]
      intro hmem
      have:=(List.mem_filter.1 hmem).2
      simp at this
    · by_cases ha10 : 10 ≤ a
      · rw [vx (Or.inr ha10),List.count_eq_zero]
        intro hmem
        have:=wn (fun _ h=>uf h) (List.mem_filter.1 hmem).1
        omega
      · let i : Fin 9:=⟨a - 1,by omega⟩
        have hai : i.1+1=a:=by simp [i];omega
        rw [← hai,uJ,uU (by omega)]
        rfl
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h2 h1) hp1 hp2 hperm
private lemma kc {n x : ℕ} (hx : (Nat.digits 10 x).length=n) :
    2*qA (phi n x) ≤ n:=by
  have hlen : (qN (phi n x)).length ≤ (zf n (ds x)).length:=by
    rw [← y7 hx]
    exact List.length_filter_le _ _
  rw [wD,yo] at hlen
  omega
private lemma wt {n x : ℕ} (hx : (Nat.digits 10 x).length=n) :
    OMA.S_oeis_a164736.K x=zS n (phi n x):=by
  unfold OMA.S_oeis_a164736.K
  rw [vA x]
  change Nat.ofDigits 10 (ds x) - Nat.ofDigits 10 (ds x).reverse=zS n (phi n x)
  rw [w2 (by rw [vg,hx]) (wQ x)]
  have hmap : ∑ j ∈ Finset.range (n / 2),
      ((ds x).getD (n - 1 - j) 0 - (ds x).getD j 0)*(10 ^ (n - 1 - j) - 10 ^ j) =
      ∑ j ∈ Finset.range (zf n (ds x)).length,
        (zf n (ds x)).getD j 0*(10 ^ (n - 1 - j) - 10 ^ j):=by
    rw [yo]
    refine Finset.sum_congr rfl fun j hj=>?_
    rw [zf,w8 _ (Finset.mem_range.1 hj)]
  rw [hmap,kW (yw (by rw [vg,hx]) (wQ x)),
    y7 hx]
  rfl
private lemma wd {n:ℕ} (hn : 1 ≤ n) {c:qE}
    (hc2 : 2*qA c ≤ n) :
    (Nat.digits 10 (zS n c)).length=n ↔ qO n c:=by
  constructor
  · intro hlen
    refine ⟨?_,hc2,?_⟩
    · by_contra h0
      have hv0 : qA c=0:=by omega
      have hd0 : (qN c).length=0:=by rw [wD,hv0]
      have hval0 : zS n c=0:=by simp [zS,hd0]
      rw [hval0,Nat.digits_zero,List.length_nil] at hlen
      omega
    · rintro ⟨hv1,hc0⟩
      have hdel : qN c=[1]:=by
        have h1 : c 1=0:=by unfold qA at hv1;omega
        have h2 : c 2=0:=by unfold qA at hv1;omega
        have h3 : c 3=0:=by unfold qA at hv1;omega
        have h4 : c 4=0:=by unfold qA at hv1;omega
        have h5 : c 5=0:=by unfold qA at hv1;omega
        have h6 : c 6=0:=by unfold qA at hv1;omega
        have h7 : c 7=0:=by unfold qA at hv1;omega
        have h8 : c 8=0:=by unfold qA at hv1;omega
        simp [qN,hc0,h1,h2,h3,h4,h5,h6,h7,h8]
      have hval : zS n c=10 ^ (n - 1) - 1:=by
        simp [zS,hdel]
      have hn2 : 2 ≤ n:=by omega
      have hpow_pos : 10 ≤ 10 ^ (n - 1):=by
        have:=Nat.pow_le_pow_right (by omega : 1 ≤ 10) (by omega : 1 ≤ n - 1)
        simpa using this
      have hne : Nat.digits 10 (zS n c) ≠ []:=by
        intro he
        have:=congrArg List.length he
        simp only [List.length_nil] at this
        omega
      have hlast : (Nat.digits 10 (zS n c)).getLast hne ≠ 0 :=
        Nat.getLast_digit_ne_zero 10 (by rw [hval];omega)
      have hge:=u5 hne hlast
      rw [Nat.ofDigits_digits,hlen] at hge
      rw [hval] at hge
      omega
  · exact zT
private lemma vI {n x : ℕ} (hn : 1 ≤ n)
    (hx : (Nat.digits 10 x).length=n) :
    (Nat.digits 10 (OMA.S_oeis_a164736.K x)).length=n ↔ qO n (phi n x):=by
  rw [wt hx]
  exact wd hn (kc hx)
private lemma jq (x a : ℕ) (xs : List ℕ) :
    (wS (x :: xs)).countP (fun y=>decide (y ≤ a))+(if x=a then 1 else 0) =
      (x :: xs).countP (fun y=>decide (y ≤ a)):=by
  simp only [wS,List.countP_cons]
  by_cases h1 : x ≤ a <;> by_cases h2 : x+1 ≤ a <;>
    simp only [h1,h2,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> omega
private lemma jo {x:ℕ} (hx : 1 ≤ x) (a:ℕ) (xs : List ℕ) :
    (wh (x :: xs)).countP (fun y=>decide (y ≤ a)) =
      (x :: xs).countP (fun y=>decide (y ≤ a))+(if x=a+1 then 1 else 0):=by
  simp only [wh,List.countP_cons]
  by_cases h1 : x - 1 ≤ a <;> by_cases h2 : x ≤ a <;>
    simp only [h1,h2,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> omega
private lemma jn {n:ℕ} {c:qE} (hv : qO n c)
    {a:ℕ} (ha : a ≤ 8) :
    (yF n c).countP (fun x=>decide (x ≤ a))=qd c a:=by
  rcases hv with ⟨hc1,_,_⟩
  obtain ⟨t,ht⟩:=ya hc1
  obtain ⟨r,hr⟩:=zj hc1
  have hmax_b:=un hc1
  have hmin_b:=vN hc1
  have hiff_max : (9 - qV c=a) ↔ (qV c=9 - a):=by omega
  have hinc_cnt : (wS ((qN c).map (9 - ·))).countP (fun x=>decide (x ≤ a)) +
      (if qV c=9 - a then 1 else 0) =
      ((qN c).map (9 - ·)).countP (fun x=>decide (x ≤ a)):=by
    rw [ht,List.map_cons]
    simp only [← hiff_max]
    exact jq (9 - qV c) a (t.map (9 - ·))
  have hinc_ge : (if qV c=9 - a then 1 else 0) ≤
      ((qN c).map (9 - ·)).countP (fun x=>decide (x ≤ a)):=by
    rw [← hinc_cnt]
    omega
  have hrep_cnt : (List.replicate (n - 2*(qN c).length) 9).countP
      (fun x=>decide (x ≤ a))=0:=by
    rw [List.countP_eq_zero]
    intro x hx
    rw [(List.mem_replicate.1 hx).2]
    simp only [decide_eq_true_eq]
    omega
  have hdec_cnt : (wh (qN c).reverse).countP (fun x=>decide (x ≤ a)) =
      (qN c).reverse.countP (fun x=>decide (x ≤ a)) +
        (if qf c=a+1 then 1 else 0):=by
    rw [hr]
    exact jo hmin_b.1 a r
  have htot : (yF n c).countP (fun x=>decide (x ≤ a)) =
      ((qN c).map (9 - ·)).countP (fun x=>decide (x ≤ a)) +
        (qN c).countP (fun x=>decide (x ≤ a)) +
        (if qf c=a+1 then 1 else 0) -
        (if qV c=9 - a then 1 else 0):=by
    unfold yF
    rw [List.countP_append,List.countP_append,hrep_cnt,hdec_cnt,List.countP_reverse]
    omega
  rw [htot,List.countP_map]
  clear hinc_cnt hinc_ge hrep_cnt hdec_cnt htot ht hr
  interval_cases a <;>
    simp only [qd,qN,Function.comp_def,List.countP_append,List.countP_replicate] <;>
    norm_num <;>
    congr 1 <;>
    congr 1 <;>
    (try unfold qA) <;>
    omega
private lemma vH (s : List ℕ) (a:ℕ) :
    s.countP (fun x=>decide (x ≤ a))+s.countP (fun x=>decide (a+1 ≤ x))=s.length:=by
  induction s with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.countP_cons,List.length_cons]
    by_cases h : x ≤ a
    · have h' : ¬ (a+1 ≤ x):=by omega
      simp only [h,h',decide_true,decide_false,Bool.false_eq_true,↓reduceIte]
      omega
    · have h' : a+1 ≤ x:=by omega
      simp only [h,h',decide_true,decide_false,Bool.false_eq_true,↓reduceIte]
      omega
private lemma wA {n:ℕ} {c:qE} (hv : qO n c)
    {a:ℕ} (ha : a ≤ 8) :
    (ds (zS n c)).countP (fun x=>decide (x ≤ a))=qd c a:=by
  rw [(u9 (zS n c)).countP_eq,jy hv]
  exact jn hv ha
private lemma wv {n:ℕ} {c:qE} (hv : qO n c)
    {u:ℕ} (hu1 : 1 ≤ u) (hu9 : u ≤ 9) :
    (ds (zS n c)).countP (fun x=>decide (u ≤ x))=qU n c u:=by
  have heq : (fun x : ℕ=>decide (u ≤ x))=(fun x : ℕ=>decide ((u - 1)+1 ≤ x)):=by
    funext x
    simp only [decide_eq_decide]
    omega
  have hsum:=vH (ds (zS n c)) (u - 1)
  rw [vg,zT hv,wA hv (by omega),← heq] at hsum
  unfold qU
  omega
private lemma wX {s : List ℕ} (hs : s.Pairwise (· ≤ ·))
    {j:ℕ} (hj : j < s.length) (a:ℕ) :
    s.getD j 0 ≤ a ↔ j < s.countP (fun x=>decide (x ≤ a)):=by
  induction s generalizing j with
  | nil=>simp at hj
  | cons x xs ih =>
    rcases List.pairwise_cons.1 hs with ⟨hx,hxs⟩
    by_cases hxa : x ≤ a
    · simp only [List.countP_cons,hxa,decide_true,↓reduceIte]
      cases j with
      | zero=>simp [hxa]
      | succ j =>
        rw [getD_cons_succ,ih hxs (Nat.lt_of_succ_lt_succ hj)]
        omega
    · have hzero : (x :: xs).countP (fun y=>decide (y ≤ a))=0:=by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.1 hy with rfl | hys
        · exact hxa
        · have:=hx y hys;omega
      rw [hzero]
      have hmem:=vk hj
      have hnot : ¬ ((x :: xs).getD j 0 ≤ a):=by
        rcases List.mem_cons.1 hmem with h | h
        · omega
        · have:=hx _ h;omega
      exact ⟨fun h=>absurd h hnot,fun h=>by omega⟩
private lemma yN {r : List ℕ} (hr : r.Pairwise (· ≥ ·))
    {j:ℕ} (hj : j < r.length) (u:ℕ) :
    u ≤ r.getD j 0 ↔ j < r.countP (fun x=>decide (u ≤ x)):=by
  induction r generalizing j with
  | nil=>simp at hj
  | cons x xs ih =>
    rcases List.pairwise_cons.1 hr with ⟨hx,hxs⟩
    by_cases hux : u ≤ x
    · simp only [List.countP_cons,hux,decide_true,↓reduceIte]
      cases j with
      | zero=>simp [hux]
      | succ j =>
        rw [getD_cons_succ,ih hxs (Nat.lt_of_succ_lt_succ hj)]
        omega
    · have hzero : (x :: xs).countP (fun y=>decide (u ≤ y))=0:=by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.1 hy with rfl | hys
        · exact hux
        · have:=hx y hys;omega
      rw [hzero]
      have hmem:=vk hj
      have hnot : ¬ (u ≤ (x :: xs).getD j 0):=by
        rcases List.mem_cons.1 hmem with h | h
        · omega
        · have:=hx _ h;omega
      exact ⟨fun h=>absurd h hnot,fun h=>by omega⟩
private lemma kD {s : List ℕ} {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) :
    s.countP (fun x=>decide (u₂ ≤ x)) ≤ s.countP (fun x=>decide (u₁ ≤ x)):=by
  induction s with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    by_cases h2 : u₂ ≤ x
    · have h1 : u₁ ≤ x:=le_trans hu h2
      simp only [h1,h2,decide_true,↓reduceIte];omega
    · by_cases h1 : u₁ ≤ x <;>
        simp only [h1,h2,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> omega
private lemma qz (A B : ℕ → ℕ) {k a : ℕ}
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (ha : a ≤ 9 - k) :
    min (A a) (B (a+k)) ≤ qK A B k:=by
  interval_cases k <;> interval_cases a <;>
    simp only [qK,Nat.zero_add,Nat.reduceAdd,le_max_iff,le_refl,true_or,or_true]
private lemma zI (A B : ℕ → ℕ) {k C : ℕ}
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (h : ∀ a,min (A a) (B (a+k)) ≤ C) :
    qK A B k ≤ C:=by
  interval_cases k <;> simp only [qK,max_le_iff] <;>
    repeat' first | exact h _ | refine ⟨h _,?_⟩
private lemma yr {n:ℕ} {s : List ℕ}
    (hlen : s.length=n) (hs : s.Pairwise (· ≤ ·)) (hlt : ∀ x ∈ s,x < 10)
    {k:ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    (zf n s).countP (fun d=>decide (k ≤ d)) =
      qK (fun a=>s.countP (fun x=>decide (x ≤ a)))
        (fun u=>s.countP (fun x=>decide (u ≤ x))) k:=by
  let A : ℕ → ℕ:=fun a=>s.countP (fun x=>decide (x ≤ a))
  let B : ℕ → ℕ:=fun u=>s.countP (fun x=>decide (u ≤ x))
  by_cases hk9 : k=10
  · subst hk9
    simp only [qK]
    rw [List.countP_eq_zero]
    intro d hd
    have:=wn hlt hd
    simp only [decide_eq_true_eq]
    omega
  have hk_le9 : k ≤ 9:=by omega
  have hmin_le : ∀ a,min (A a) (B (a+k)) ≤ (zf n s).countP (fun d=>decide (k ≤ d)):=by
    intro a
    set r:=min (A a) (B (a+k))
    have hrA : r ≤ s.countP (fun x=>decide (x ≤ a)):=min_le_left _ _
    have hrB : r ≤ s.countP (fun x=>decide (a+k ≤ x)):=min_le_right _ _
    by_cases hr0 : r=0
    · omega
    have hsum : s.countP (fun x=>decide (x ≤ a))+s.countP (fun x=>decide (a+k ≤ x)) ≤ n:=by
      have hmono : s.countP (fun x=>decide (a+k ≤ x)) ≤
          s.countP (fun x=>decide (a+1 ≤ x)):=kD (by omega)
      have htot:=vH s a
      rw [hlen] at htot
      omega
    have hr_half : r ≤ n / 2:=by omega
    have hj_half : r - 1 < n / 2:=by omega
    have hj_len : r - 1 < s.length:=by omega
    have hrev_len : r - 1 < s.reverse.length:=by simp [hlen];omega
    have hs1 : s.getD (r - 1) 0 ≤ a :=
      (wX hs hj_len a).2 (by omega)
    have hs2 : a+k ≤ s.getD (n - 1 - (r - 1)) 0:=by
      have hrev_ge:=(yN (List.pairwise_reverse.2 hs) hrev_len (a+k)).2
        (by rw [List.countP_reverse];omega)
      rwa [wy hj_len,hlen] at hrev_ge
    have hdiff_ge : k ≤ (zf n s).getD (r - 1) 0:=by
      rw [zf,w8 _ hj_half]
      omega
    have hlt_cnt:=(yN (yw hlen hs)
      (by rw [yo];exact hj_half) k).1 hdiff_ge
    omega
  have hex_ge : ∃ a ≤ 9 - k,
      (zf n s).countP (fun d=>decide (k ≤ d)) ≤ min (A a) (B (a+k)):=by
    set C:=(zf n s).countP (fun d=>decide (k ≤ d))
    by_cases hC0 : C=0
    · exact ⟨0,by omega,by omega⟩
    have hC_le : C ≤ n / 2:=by
      have:=List.countP_le_length (p:=fun d=>decide (k ≤ d)) (l:=zf n s)
      rw [yo] at this
      exact this
    have hj_half : C - 1 < n / 2:=by omega
    have hj_len : C - 1 < s.length:=by omega
    have hrev_len : C - 1 < s.reverse.length:=by simp [hlen];omega
    have hdiff_ge : k ≤ (zf n s).getD (C - 1) 0 :=
      (yN (yw hlen hs)
        (by rw [yo];exact hj_half) k).2 (by omega)
    rw [zf,w8 _ hj_half] at hdiff_ge
    set a:=s.getD (C - 1) 0
    have hhi_lt : s.getD (n - 1 - (C - 1)) 0 < 10 :=
      hlt _ (vk (by omega))
    have ha_le : a ≤ 9 - k:=by omega
    have hA : C - 1 < A a:=(wX hs hj_len a).1 (le_refl a)
    have hB : C - 1 < B (a+k):=by
      have hrev_ge : a+k ≤ s.reverse.getD (C - 1) 0:=by
        rw [wy hj_len,hlen]
        omega
      have:=(yN (List.pairwise_reverse.2 hs) hrev_len (a+k)).1 hrev_ge
      rwa [List.countP_reverse] at this
    exact ⟨a,ha_le,by omega⟩
  apply le_antisymm
  · obtain ⟨a,ha,hCa⟩:=hex_ge
    exact le_trans hCa (qz A B hk1 hk_le9 ha)
  · exact zI A B hk1 hk_le9 hmin_le
private lemma jr (l : List ℕ) (m:ℕ) :
    l.count m=l.countP (fun x=>decide (m ≤ x)) - l.countP (fun x=>decide (m+1 ≤ x)):=by
  suffices h : l.count m+l.countP (fun x=>decide (m+1 ≤ x)) =
      l.countP (fun x=>decide (m ≤ x)) by omega
  induction l with
  | nil=>simp
  | cons x xs ih =>
    by_cases h1 : x=m
    · subst h1
      simp only [List.count_cons,beq_self_eq_true,↓reduceIte,List.countP_cons,le_refl,
        decide_true]
      have hnot : ¬ (x+1 ≤ x):=by omega
      simp only [hnot,decide_false,Bool.false_eq_true,↓reduceIte]
      omega
    · have hbeq : (x == m)=false:=beq_false_of_ne h1
      simp only [List.count_cons,hbeq,Bool.false_eq_true,↓reduceIte,List.countP_cons]
      by_cases h2 : m+1 ≤ x <;> by_cases h3 : m ≤ x <;>
        simp only [h2,h3,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> omega
private lemma jS {A₁ B₁ A₂ B₂ : ℕ → ℕ}
    (hA : ∀ a ≤ 8,A₁ a=A₂ a) (hB : ∀ u,1 ≤ u → u ≤ 9 → B₁ u=B₂ u) (k:ℕ) :
    qK A₁ B₁ k=qK A₂ B₂ k:=by
  by_cases hk : 1 ≤ k ∧ k ≤ 9
  · rcases hk with ⟨hk1,hk9⟩
    interval_cases k <;>
      simp only [qK,hA 0 (by omega),hA 1 (by omega),hA 2 (by omega),hA 3 (by omega),
        hA 4 (by omega),hA 5 (by omega),hA 6 (by omega),hA 7 (by omega),hA 8 (by omega),
        hB 1 (by omega) (by omega),hB 2 (by omega) (by omega),hB 3 (by omega) (by omega),
        hB 4 (by omega) (by omega),hB 5 (by omega) (by omega),hB 6 (by omega) (by omega),
        hB 7 (by omega) (by omega),hB 8 (by omega) (by omega),hB 9 (by omega) (by omega)]
  · match k with
    | 0=>rfl
    | k+10=>rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9=>exfalso;omega
private lemma zY {n:ℕ} {c:qE} (hv : qO n c) :
    phi n (zS n c)=qB n c:=by
  funext i
  unfold phi qB
  rw [jr]
  have hs_len : (ds (zS n c)).length=n:=by
    rw [vg,zT hv]
  have h1:=yr hs_len (wQ _)
    (fun _ h=>uf h) (k:=i.1+1) (by omega) (by omega)
  have h2:=yr hs_len (wQ _)
    (fun _ h=>uf h) (k:=i.1+1+1) (by omega) (by omega)
  have hg1:=jS (fun a ha=>wA hv ha)
    (fun u hu1 hu9=>wv hv hu1 hu9) (i.1+1)
  have hg2:=jS (fun a ha=>wA hv ha)
    (fun u hu1 hu9=>wv hv hu1 hu9) (i.1+2)
  rw [show i.1+1+1=i.1+2 by omega] at h2 ⊢
  rw [h1,h2,hg1,hg2]
end NS1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a164736.R1.lean#L108-L1245 (via LTS Wiki)
namespace A164736
private structure CVec where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  deriving DecidableEq
private lemma CVec.ext {a b : CVec}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4)
    (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) (h8 : a.c8 = b.c8) (h9 : a.c9 = b.c9) :
    a = b := by
  cases a; cases b; simp_all
namespace CVec
private def sum (v : CVec) : ℕ :=
  v.c0 + v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9
private def posSum (v : CVec) : ℕ :=
  v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9
private def get (v : CVec) : ℕ → ℕ
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4
  | 5 => v.c5 | 6 => v.c6 | 7 => v.c7 | 8 => v.c8 | 9 => v.c9
  | _ => 0
private def dMin (v : CVec) : ℕ :=
  if v.c1 > 0 then 1 else if v.c2 > 0 then 2 else if v.c3 > 0 then 3 else
  if v.c4 > 0 then 4 else if v.c5 > 0 then 5 else if v.c6 > 0 then 6 else
  if v.c7 > 0 then 7 else if v.c8 > 0 then 8 else 9
private def dMax (v : CVec) : ℕ :=
  if v.c9 > 0 then 9 else if v.c8 > 0 then 8 else if v.c7 > 0 then 7 else
  if v.c6 > 0 then 6 else if v.c5 > 0 then 5 else if v.c4 > 0 then 4 else
  if v.c3 > 0 then 3 else if v.c2 > 0 then 2 else 1
private def ofList (L : List ℕ) : CVec :=
  { c0 := L.count 0, c1 := L.count 1, c2 := L.count 2, c3 := L.count 3, c4 := L.count 4,
    c5 := L.count 5, c6 := L.count 6, c7 := L.count 7, c8 := L.count 8, c9 := L.count 9 }
private def toAscList (v : CVec) : List ℕ :=
  List.replicate v.c0 0 ++ List.replicate v.c1 1 ++ List.replicate v.c2 2 ++
  List.replicate v.c3 3 ++ List.replicate v.c4 4 ++ List.replicate v.c5 5 ++
  List.replicate v.c6 6 ++ List.replicate v.c7 7 ++ List.replicate v.c8 8 ++
  List.replicate v.c9 9
private def toDescList (v : CVec) : List ℕ :=
  List.replicate v.c9 9 ++ List.replicate v.c8 8 ++ List.replicate v.c7 7 ++
  List.replicate v.c6 6 ++ List.replicate v.c5 5 ++ List.replicate v.c4 4 ++
  List.replicate v.c3 3 ++ List.replicate v.c2 2 ++ List.replicate v.c1 1 ++
  List.replicate v.c0 0
private def toPosDescList (v : CVec) : List ℕ :=
  List.replicate v.c9 9 ++ List.replicate v.c8 8 ++ List.replicate v.c7 7 ++
  List.replicate v.c6 6 ++ List.replicate v.c5 5 ++ List.replicate v.c4 4 ++
  List.replicate v.c3 3 ++ List.replicate v.c2 2 ++ List.replicate v.c1 1
private lemma length_toAscList (v : CVec) : v.toAscList.length = v.sum := by
  simp [toAscList, sum]; omega
private lemma length_toDescList (v : CVec) : v.toDescList.length = v.sum := by
  simp [toDescList, sum]; omega
private lemma length_toPosDescList (v : CVec) : v.toPosDescList.length = v.posSum := by
  simp [toPosDescList, posSum]; omega
private lemma toDescList_eq_reverse_toAscList (v : CVec) :
    v.toDescList = v.toAscList.reverse := by
  simp [toDescList, toAscList, List.append_assoc]
private lemma count_toAscList (v : CVec) (a : ℕ) :
    v.toAscList.count a = v.get a := by
  have hrep : ∀ n x : ℕ, (List.replicate n x).count a = if x = a then n else 0 := by
    intro n x; rw [List.count_replicate]; simp [beq_iff_eq]
  simp only [toAscList, List.count_append, hrep]
  rcases Nat.lt_or_ge a 10 with ha | ha
  · interval_cases a <;> simp [get]
  · have h0 : 0 ≠ a := by omega
    have h1 : 1 ≠ a := by omega
    have h2 : 2 ≠ a := by omega
    have h3 : 3 ≠ a := by omega
    have h4 : 4 ≠ a := by omega
    have h5 : 5 ≠ a := by omega
    have h6 : 6 ≠ a := by omega
    have h7 : 7 ≠ a := by omega
    have h8 : 8 ≠ a := by omega
    have h9 : 9 ≠ a := by omega
    have hg : v.get a = 0 := by match a, ha with | _ + 10, _ => rfl
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hg]
private lemma pairwise_le_replicate (n x : ℕ) : List.Pairwise (· ≤ ·) (List.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun y hy => by rw [List.mem_replicate] at hy; omega, ih⟩
private lemma pairwise_le_toAscList (v : CVec) : List.Pairwise (· ≤ ·) v.toAscList := by
  unfold toAscList
  refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
  · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
    · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
      · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
        · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
          · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
            · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
              · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
                · refine List.pairwise_append.mpr ⟨pairwise_le_replicate _ _, pairwise_le_replicate _ _, ?_⟩
                  intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
                · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
              · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
            · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
          · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
        · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
      · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
  · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
private lemma eq_toAscList_of_sorted {S : List ℕ}
    (hsort : List.Pairwise (· ≤ ·) S) (hlt : ∀ x ∈ S, x < 10) :
    S = (ofList S).toAscList := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => Nat.le_antisymm hab hba) hsort
    (pairwise_le_toAscList _)
  rw [List.perm_iff_count]
  intro a
  rw [count_toAscList]
  rcases Nat.lt_or_ge a 10 with ha | ha
  · interval_cases a <;> rfl
  · have hnot : a ∉ S := fun hm => by have := hlt a hm; omega
    have hg : (ofList S).get a = 0 := by match a, ha with | _ + 10, _ => rfl
    rw [List.count_eq_zero.mpr hnot, hg]
private lemma eq_toDescList_of_sorted {S : List ℕ}
    (hsort : List.Pairwise (fun a b => b ≤ a) S) (hlt : ∀ x ∈ S, x < 10) :
    S = (ofList S).toDescList := by
  have hrev_sort : List.Pairwise (· ≤ ·) S.reverse := List.pairwise_reverse.mpr hsort
  have hrev_lt : ∀ x ∈ S.reverse, x < 10 := fun x hx => hlt x (List.mem_reverse.mp hx)
  have h1 := eq_toAscList_of_sorted hrev_sort hrev_lt
  have hof : ofList S.reverse = ofList S := by
    apply CVec.ext <;> simp [ofList]
  rw [hof] at h1
  have h2 := congrArg List.reverse h1
  rw [List.reverse_reverse, ← toDescList_eq_reverse_toAscList] at h2
  exact h2
private def botStart (D : CVec) : ℕ → ℕ
  | 0 => 0
  | 1 => D.c0
  | 2 => D.c0 + D.c1
  | 3 => D.c0 + D.c1 + D.c2
  | 4 => D.c0 + D.c1 + D.c2 + D.c3
  | 5 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4
  | 6 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5
  | 7 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5 + D.c6
  | 8 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5 + D.c6 + D.c7
  | 9 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5 + D.c6 + D.c7 + D.c8
  | _ => D.sum
private def botEnd (D : CVec) (l : ℕ) : ℕ := botStart D (l + 1)
private def topStart (D : CVec) : ℕ → ℕ
  | 9 => 0
  | 8 => D.c9
  | 7 => D.c9 + D.c8
  | 6 => D.c9 + D.c8 + D.c7
  | 5 => D.c9 + D.c8 + D.c7 + D.c6
  | 4 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5
  | 3 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4
  | 2 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3
  | 1 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2
  | 0 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2 + D.c1
  | _ => 0
private def topEnd (D : CVec) : ℕ → ℕ
  | 9 => D.c9
  | 8 => D.c9 + D.c8
  | 7 => D.c9 + D.c8 + D.c7
  | 6 => D.c9 + D.c8 + D.c7 + D.c6
  | 5 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5
  | 4 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4
  | 3 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3
  | 2 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2
  | 1 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2 + D.c1
  | 0 => D.sum
  | _ => 0
private lemma getElem?_append_replicate {l : List ℕ} {k x i : ℕ} (hi : l.length ≤ i) (hi2 : i < l.length + k) :
    (l ++ List.replicate k x)[i]? = some x := by
  rw [List.getElem?_append_right hi, List.getElem?_replicate]
  simp [show i - l.length < k by omega]
private lemma toAscList_getD_eq_of_range (D : CVec) {l i : ℕ} (hl : l < 10)
    (h1 : botStart D l ≤ i) (h2 : i < botEnd D l) :
    D.toAscList.getD i 0 = l := by
  unfold List.getD
  interval_cases l <;>
  · simp only [botStart, botEnd, sum] at h1 h2
    unfold toAscList
    repeat (first
      | rw [List.getElem?_append_left (by simp; omega)]
      | (rw [getElem?_append_replicate (by simp; omega) (by simp; omega)]; rfl)
      | (rw [List.getElem?_replicate]; simp [h2]))
private lemma toAscList_getD_lt_ten (D : CVec) (i : ℕ) : D.toAscList.getD i 0 < 10 := by
  rcases Nat.lt_or_ge i D.sum with hi | hi
  · have hcov : (botStart D 0 ≤ i ∧ i < botEnd D 0) ∨ (botStart D 1 ≤ i ∧ i < botEnd D 1) ∨
        (botStart D 2 ≤ i ∧ i < botEnd D 2) ∨ (botStart D 3 ≤ i ∧ i < botEnd D 3) ∨
        (botStart D 4 ≤ i ∧ i < botEnd D 4) ∨ (botStart D 5 ≤ i ∧ i < botEnd D 5) ∨
        (botStart D 6 ≤ i ∧ i < botEnd D 6) ∨ (botStart D 7 ≤ i ∧ i < botEnd D 7) ∨
        (botStart D 8 ≤ i ∧ i < botEnd D 8) ∨ (botStart D 9 ≤ i ∧ i < botEnd D 9) := by
      simp only [botStart, botEnd, sum] at hi ⊢; omega
    rcases hcov with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [toAscList_getD_eq_of_range D (by decide : 0 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 1 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 2 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 3 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 4 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 5 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 6 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 7 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 8 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 9 < 10) a b]; decide
  · unfold List.getD
    rw [List.getElem?_eq_none (by rw [length_toAscList]; exact hi)]
    decide
private lemma toAscList_getD_iff (D : CVec) {i l : ℕ} (hi : i < D.sum) (hl : l < 10) :
    D.toAscList.getD i 0 = l ↔ botStart D l ≤ i ∧ i < botEnd D l := by
  constructor
  · intro heq
    have hcov : (botStart D 0 ≤ i ∧ i < botEnd D 0) ∨ (botStart D 1 ≤ i ∧ i < botEnd D 1) ∨
        (botStart D 2 ≤ i ∧ i < botEnd D 2) ∨ (botStart D 3 ≤ i ∧ i < botEnd D 3) ∨
        (botStart D 4 ≤ i ∧ i < botEnd D 4) ∨ (botStart D 5 ≤ i ∧ i < botEnd D 5) ∨
        (botStart D 6 ≤ i ∧ i < botEnd D 6) ∨ (botStart D 7 ≤ i ∧ i < botEnd D 7) ∨
        (botStart D 8 ≤ i ∧ i < botEnd D 8) ∨ (botStart D 9 ≤ i ∧ i < botEnd D 9) := by
      simp only [botStart, botEnd, sum] at hi ⊢; omega
    rcases hcov with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 0 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 1 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 2 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 3 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 4 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 5 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 6 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 7 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 8 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 9 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
  · exact fun ⟨h1, h2⟩ => toAscList_getD_eq_of_range D hl h1 h2
private lemma toAscList_rev_getD_iff (D : CVec) {i h : ℕ} (hi : i < D.sum) (hh : h < 10) :
    D.toAscList.getD (D.sum - 1 - i) 0 = h ↔ topStart D h ≤ i ∧ i < topEnd D h := by
  rw [toAscList_getD_iff D (by omega) hh]
  interval_cases h <;> simp only [botStart, botEnd, topStart, topEnd, sum] at hi ⊢ <;> omega
private lemma botEnd_le_botStart (D : CVec) {a b : ℕ} (hab : a < b) (hb : b < 10) :
    botEnd D a ≤ botStart D b := by
  interval_cases b <;> interval_cases a <;> simp only [botStart, botEnd] <;> omega
private lemma toAscList_mono (D : CVec) {i j : ℕ} (hij : i ≤ j) (hj : j < D.sum) :
    D.toAscList.getD i 0 ≤ D.toAscList.getD j 0 := by
  have hi : i < D.sum := lt_of_le_of_lt hij hj
  have hli := toAscList_getD_lt_ten D i
  have hlj := toAscList_getD_lt_ten D j
  have ⟨ai, bi⟩ := (toAscList_getD_iff D hi hli).mp rfl
  have ⟨aj, bj⟩ := (toAscList_getD_iff D hj hlj).mp rfl
  by_contra hgt
  have hgt' : D.toAscList.getD j 0 < D.toAscList.getD i 0 := Nat.lt_of_not_ge hgt
  have hbe := botEnd_le_botStart D hgt' hli
  omega
private def pairCount (m : ℕ) (D : CVec) (h l : ℕ) : ℕ :=
  min (min (topEnd D h) (botEnd D l)) m - max (topStart D h) (botStart D l)
private def pairDiffCVec (m : ℕ) (D : CVec) : CVec where
  c0 := pairCount m D 0 0 + pairCount m D 1 1 + pairCount m D 2 2 + pairCount m D 3 3 +
        pairCount m D 4 4 + pairCount m D 5 5 + pairCount m D 6 6 + pairCount m D 7 7 +
        pairCount m D 8 8 + pairCount m D 9 9
  c1 := pairCount m D 1 0 + pairCount m D 2 1 + pairCount m D 3 2 + pairCount m D 4 3 +
        pairCount m D 5 4 + pairCount m D 6 5 + pairCount m D 7 6 + pairCount m D 8 7 +
        pairCount m D 9 8
  c2 := pairCount m D 2 0 + pairCount m D 3 1 + pairCount m D 4 2 + pairCount m D 5 3 +
        pairCount m D 6 4 + pairCount m D 7 5 + pairCount m D 8 6 + pairCount m D 9 7
  c3 := pairCount m D 3 0 + pairCount m D 4 1 + pairCount m D 5 2 + pairCount m D 6 3 +
        pairCount m D 7 4 + pairCount m D 8 5 + pairCount m D 9 6
  c4 := pairCount m D 4 0 + pairCount m D 5 1 + pairCount m D 6 2 + pairCount m D 7 3 +
        pairCount m D 8 4 + pairCount m D 9 5
  c5 := pairCount m D 5 0 + pairCount m D 6 1 + pairCount m D 7 2 + pairCount m D 8 3 +
        pairCount m D 9 4
  c6 := pairCount m D 6 0 + pairCount m D 7 1 + pairCount m D 8 2 + pairCount m D 9 3
  c7 := pairCount m D 7 0 + pairCount m D 8 1 + pairCount m D 9 2
  c8 := pairCount m D 8 0 + pairCount m D 9 1
  c9 := pairCount m D 9 0
private def diffSeq (m : ℕ) (S : List ℕ) : List ℕ :=
  (List.range m).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0
open Classical in
private lemma filter_pair_card (D : CVec) {m h l : ℕ} (hm : 2 * m ≤ D.sum) (hh : h < 10) (hl : l < 10) :
    ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 = h ∧ D.toAscList.getD i 0 = l).card =
    pairCount m D h l := by
  have heq : ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 = h ∧ D.toAscList.getD i 0 = l) =
      Finset.Ico (max (topStart D h) (botStart D l)) (min (min (topEnd D h) (botEnd D l)) m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨him, h1, h2⟩
      have hiD : i < D.sum := by omega
      have ⟨ts, te⟩ := (toAscList_rev_getD_iff D hiD hh).mp h1
      have ⟨bs, be⟩ := (toAscList_getD_iff D hiD hl).mp h2
      omega
    · intro ⟨hlo, hhi⟩
      have him : i < m := by omega
      have hiD : i < D.sum := by omega
      refine ⟨him, ?_, ?_⟩
      · exact (toAscList_rev_getD_iff D hiD hh).mpr ⟨by omega, by omega⟩
      · exact (toAscList_getD_iff D hiD hl).mpr ⟨by omega, by omega⟩
  rw [heq, Nat.card_Ico, pairCount]
open Classical in
private lemma count_map_range (m : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    ((List.range m).map f).count d = ((Finset.range m).filter fun i => f i = d).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs with h
    · simp [h, Nat.add_comm]
    · simp [h]
open Classical in
private lemma filter_diff_eq_sum_pairs (D : CVec) {m d : ℕ} (hm : 2 * m ≤ D.sum) (hd : d < 10) :
    ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0 = d).card =
    ∑ l ∈ Finset.range (10 - d), pairCount m D (l + d) l := by
  have hbi : ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0 = d) =
      (Finset.range (10 - d)).biUnion fun l =>
        (Finset.range m).filter fun i =>
          D.toAscList.getD (D.sum - 1 - i) 0 = l + d ∧ D.toAscList.getD i 0 = l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨him, hsub⟩
      have hle : D.toAscList.getD i 0 ≤ D.toAscList.getD (D.sum - 1 - i) 0 :=
        toAscList_mono D (by omega) (by omega)
      have hhi_lt : D.toAscList.getD (D.sum - 1 - i) 0 < 10 :=
        toAscList_getD_lt_ten D (D.sum - 1 - i)
      refine ⟨D.toAscList.getD i 0, by omega, him, by omega, rfl⟩
    · rintro ⟨l, _, him, h1, h2⟩
      exact ⟨him, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact filter_pair_card D hm (by omega) (by omega)
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    omega
private lemma ofList_diffSeq_toAscList (D : CVec) {m : ℕ} (hm : 2 * m ≤ D.sum) :
    ofList (diffSeq m D.toAscList) = pairDiffCVec m D := by
  have hc : ∀ d < 10, (diffSeq m D.toAscList).count d =
      ∑ l ∈ Finset.range (10 - d), pairCount m D (l + d) l := by
    intro d hd
    unfold diffSeq
    rw [length_toAscList, count_map_range, filter_diff_eq_sum_pairs D hm hd]
  apply CVec.ext
  · change (diffSeq m D.toAscList).count 0 = _; rw [hc 0 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 1 = _; rw [hc 1 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 2 = _; rw [hc 2 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 3 = _; rw [hc 3 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 4 = _; rw [hc 4 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 5 = _; rw [hc 5 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 6 = _; rw [hc 6 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 7 = _; rw [hc 7 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 8 = _; rw [hc 8 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 9 = _; rw [hc 9 (by decide)]; simp [pairDiffCVec]
end CVec
end A164736
namespace A164736
private def K (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (a ≤ b)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (b ≤ a))
open Classical in
private noncomputable def pts (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun x =>
    Function.minimalPeriod K x = 5 ∧ ∀ i < 5, (Nat.digits 10 (K^[i] x)).length = n
namespace CVec
private lemma dMin_bounds (v : CVec) : 1 ≤ v.dMin ∧ v.dMin ≤ 9 := by
  unfold dMin; split_ifs <;> omega
private lemma dMax_bounds (v : CVec) : 1 ≤ v.dMax ∧ v.dMax ≤ 9 := by
  unfold dMax; split_ifs <;> omega
private lemma dMin_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMin := by
  unfold dMin posSum at *
  split_ifs <;> simp_all [get]
private lemma dMax_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMax := by
  unfold dMax posSum at *
  split_ifs <;> simp_all [get]
private lemma dMin_le_dMax {v : CVec} (hpos : 0 < v.posSum) : v.dMin ≤ v.dMax := by
  unfold dMin dMax posSum at *
  split_ifs <;> omega
private lemma get_eq_zero_of_lt_dMin {v : CVec} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < v.dMin) :
    v.get k = 0 := by
  have hk9 : k < 9 := lt_of_lt_of_le hk (dMin_bounds v).2
  unfold dMin at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
private lemma get_eq_zero_of_gt_dMax {v : CVec} {k : ℕ} (hk9 : k ≤ 9) (hk : v.dMax < k) :
    v.get k = 0 := by
  have hk1 : 1 < k := lt_of_le_of_lt (dMax_bounds v).1 hk
  unfold dMax at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
private lemma ite_dMin_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMin = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMin_pos hpos
  · exact Nat.zero_le _
private lemma ite_dMax_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMax = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMax_pos hpos
  · exact Nat.zero_le _
private def digitCounts (p : ℕ) (v : CVec) : CVec :=
  let dm := v.dMin
  let dx := v.dMax
  { c0 := (v.c9 - if dx = 9 then 1 else 0) + (if dm = 1 then 1 else 0)
    c1 := (if dx = 9 then 1 else 0) + (v.c8 - if dx = 8 then 1 else 0) +
          (if dm = 2 then 1 else 0) + (v.c1 - if dm = 1 then 1 else 0)
    c2 := (if dx = 8 then 1 else 0) + (v.c7 - if dx = 7 then 1 else 0) +
          (if dm = 3 then 1 else 0) + (v.c2 - if dm = 2 then 1 else 0)
    c3 := (if dx = 7 then 1 else 0) + (v.c6 - if dx = 6 then 1 else 0) +
          (if dm = 4 then 1 else 0) + (v.c3 - if dm = 3 then 1 else 0)
    c4 := (if dx = 6 then 1 else 0) + (v.c5 - if dx = 5 then 1 else 0) +
          (if dm = 5 then 1 else 0) + (v.c4 - if dm = 4 then 1 else 0)
    c5 := (if dx = 5 then 1 else 0) + (v.c4 - if dx = 4 then 1 else 0) +
          (if dm = 6 then 1 else 0) + (v.c5 - if dm = 5 then 1 else 0)
    c6 := (if dx = 4 then 1 else 0) + (v.c3 - if dx = 3 then 1 else 0) +
          (if dm = 7 then 1 else 0) + (v.c6 - if dm = 6 then 1 else 0)
    c7 := (if dx = 3 then 1 else 0) + (v.c2 - if dx = 2 then 1 else 0) +
          (if dm = 8 then 1 else 0) + (v.c7 - if dm = 7 then 1 else 0)
    c8 := (if dx = 2 then 1 else 0) + (v.c1 - if dx = 1 then 1 else 0) +
          (if dm = 9 then 1 else 0) + (v.c8 - if dm = 8 then 1 else 0)
    c9 := (if dx = 1 then 1 else 0) + (2 * v.c0 + p) + (v.c9 - if dm = 9 then 1 else 0) }
private lemma sum_digitCounts {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    (digitCounts p v).sum = 2 * v.sum + p := by
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have m1 := ite_dMin_le hpos 1; have m2 := ite_dMin_le hpos 2; have m3 := ite_dMin_le hpos 3
  have m4 := ite_dMin_le hpos 4; have m5 := ite_dMin_le hpos 5; have m6 := ite_dMin_le hpos 6
  have m7 := ite_dMin_le hpos 7; have m8 := ite_dMin_le hpos 8; have m9 := ite_dMin_le hpos 9
  have x1 := ite_dMax_le hpos 1; have x2 := ite_dMax_le hpos 2; have x3 := ite_dMax_le hpos 3
  have x4 := ite_dMax_le hpos 4; have x5 := ite_dMax_le hpos 5; have x6 := ite_dMax_le hpos 6
  have x7 := ite_dMax_le hpos 7; have x8 := ite_dMax_le hpos 8; have x9 := ite_dMax_le hpos 9
  simp only [get] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
  unfold digitCounts sum
  dsimp only
  generalize v.dMin = dm at *
  generalize v.dMax = dx at *
  omega
private def stepCVec (p : ℕ) (v : CVec) : Option CVec :=
  if v.posSum = 0 ∨ (v.posSum = 1 ∧ v.dMax = 1) then none
  else some (pairDiffCVec v.sum (digitCounts p v))
private def nextCVec (p : ℕ) (v : CVec) : CVec :=
  pairDiffCVec v.sum (digitCounts p v)
private def valOf (n : ℕ) (v : CVec) : ℕ :=
  ∑ i ∈ Finset.range (n / 2), v.toDescList.getD i 0 * (10 ^ (n - 1 - i) - 10 ^ i)
private def countsOf (n x : ℕ) : CVec :=
  ofList (diffSeq (n / 2) ((Nat.digits 10 x).mergeSort fun a b => decide (a ≤ b)))
private lemma ofDigits_eq_sum (L : List ℕ) :
    Nat.ofDigits 10 L = ∑ i ∈ Finset.range L.length, L.getD i 0 * 10 ^ i := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [Finset.mul_sum]
    have hmul : ∀ i ∈ Finset.range t.length, 10 * (t.getD i 0 * 10 ^ i) = t.getD i 0 * (10 * 10 ^ i) :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hmul]
    omega
private lemma ofDigits_replicate_nine (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) = 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ']
    have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    omega
private lemma getD_reverse {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.reverse.getD i 0 = L.getD (L.length - 1 - i) 0 := by
  unfold List.getD
  rw [List.getElem?_reverse hi]
private lemma ofDigits_sub_reverse_toAscList (D : CVec) :
    Nat.ofDigits 10 D.toAscList - Nat.ofDigits 10 D.toAscList.reverse =
      ∑ i ∈ Finset.range (D.sum / 2),
        (D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0) *
          (10 ^ (D.sum - 1 - i) - 10 ^ i) := by
  have hlen : D.toAscList.length = D.sum := length_toAscList D
  have hz : ((Nat.ofDigits 10 D.toAscList : ℕ) : ℤ) - ((Nat.ofDigits 10 D.toAscList.reverse : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (D.sum / 2),
        ((D.toAscList.getD (D.sum - 1 - i) 0 : ℤ) - (D.toAscList.getD i 0 : ℤ)) *
          ((10 : ℤ) ^ (D.sum - 1 - i) - (10 : ℤ) ^ i) := by
    rw [ofDigits_eq_sum D.toAscList, ofDigits_eq_sum D.toAscList.reverse, List.length_reverse, hlen]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hrev_term : ∀ i ∈ Finset.range D.sum,
        (D.toAscList.getD i 0 : ℤ) * (10 : ℤ) ^ i - (D.toAscList.reverse.getD i 0 : ℤ) * (10 : ℤ) ^ i =
        ((D.toAscList.getD i 0 : ℤ) - (D.toAscList.getD (D.sum - 1 - i) 0 : ℤ)) * (10 : ℤ) ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [getD_reverse (by omega), hlen]
      ring
    rw [Finset.sum_congr rfl hrev_term]
    let f : ℕ → ℤ := fun i =>
      ((D.toAscList.getD i 0 : ℤ) - (D.toAscList.getD (D.sum - 1 - i) 0 : ℤ)) * (10 : ℤ) ^ i
    change ∑ i ∈ Finset.range D.sum, f i = _
    set m := D.sum / 2
    rcases Nat.mod_two_eq_zero_or_one D.sum with hp | hp
    · have hn : D.sum = m + m := by omega
      rw [hn, Finset.sum_range_add]
      have href : ∑ x ∈ Finset.range m, f (m + x) = ∑ i ∈ Finset.range m, f ((m + m) - 1 - i) := by
        rw [← Finset.sum_range_reflect (fun x => f (m + x)) m]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; congr 1; omega
      rw [href, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; dsimp only [f]
      rw [← hn, show D.sum - 1 - (D.sum - 1 - i) = i by omega]; ring
    · have hn : D.sum = (m + 1) + m := by omega
      rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
      have hmid : f m = 0 := by dsimp only [f]; rw [show D.sum - 1 - m = m by omega]; ring
      have href : ∑ x ∈ Finset.range m, f (m + 1 + x) =
          ∑ i ∈ Finset.range m, f (((m + 1) + m) - 1 - i) := by
        rw [← Finset.sum_range_reflect (fun x => f (m + 1 + x)) m]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; congr 1; omega
      rw [hmid, add_zero, href, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; dsimp only [f]
      rw [← hn, show D.sum - 1 - (D.sum - 1 - i) = i by omega]; ring
  have hnonneg : ∀ i ∈ Finset.range (D.sum / 2),
      D.toAscList.getD i 0 ≤ D.toAscList.getD (D.sum - 1 - i) 0 ∧
      10 ^ i ≤ 10 ^ (D.sum - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨toAscList_mono D (by omega) (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hrhs_cast : ((∑ i ∈ Finset.range (D.sum / 2),
      (D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0) *
        (10 ^ (D.sum - 1 - i) - 10 ^ i) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (D.sum / 2),
        ((D.toAscList.getD (D.sum - 1 - i) 0 : ℤ) - (D.toAscList.getD i 0 : ℤ)) *
          ((10 : ℤ) ^ (D.sum - 1 - i) - (10 : ℤ) ^ i) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hnonneg i hi
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast; rfl
  rw [← hrhs_cast] at hz
  have hle : Nat.ofDigits 10 D.toAscList.reverse ≤ Nat.ofDigits 10 D.toAscList := by omega
  have hz' : ((Nat.ofDigits 10 D.toAscList - Nat.ofDigits 10 D.toAscList.reverse : ℕ) : ℤ) =
      ((∑ i ∈ Finset.range (D.sum / 2),
        (D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0) *
          (10 ^ (D.sum - 1 - i) - 10 ^ i) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]; exact hz
  exact Int.ofNat.inj hz'
private lemma pairwise_ge_diffSeq (D : CVec) {m : ℕ} (hm : 2 * m ≤ D.sum) :
    List.Pairwise (fun a b => b ≤ a) (diffSeq m D.toAscList) := by
  unfold diffSeq
  rw [List.pairwise_map, length_toAscList]
  have hr : List.Pairwise (· < ·) (List.range m) := List.pairwise_lt_range
  refine hr.imp_of_mem fun {i j} hi hj hij => ?_
  rw [List.mem_range] at hi hj
  have h1 : D.toAscList.getD i 0 ≤ D.toAscList.getD j 0 :=
    toAscList_mono D (by omega) (by omega)
  have h2 : D.toAscList.getD (D.sum - 1 - j) 0 ≤ D.toAscList.getD (D.sum - 1 - i) 0 :=
    toAscList_mono D (by omega) (by omega)
  omega
private lemma sum_ofList_of_lt_ten {L : List ℕ} (hlt : ∀ x ∈ L, x < 10) :
    (ofList L).sum = L.length := by
  have hsort : List.Pairwise (· ≤ ·) (L.mergeSort fun a b => decide (a ≤ b)) :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) L).imp (by simp)
  have hperm := List.mergeSort_perm L (fun a b => decide (a ≤ b))
  have hlt' : ∀ x ∈ L.mergeSort (fun a b => decide (a ≤ b)), x < 10 :=
    fun x hx => hlt x (hperm.subset hx)
  have heq := eq_toAscList_of_sorted hsort hlt'
  have hof : ofList (L.mergeSort fun a b => decide (a ≤ b)) = ofList L := by
    apply CVec.ext <;> simp [ofList, hperm.count_eq]
  rw [hof] at heq
  have hlen := congrArg List.length heq
  rw [length_toAscList, hperm.length_eq] at hlen
  exact hlen.symm
private theorem K_eq_valOf_countsOf {n x : ℕ} (hlen : (Nat.digits 10 x).length = n) :
    (countsOf n x).sum = n / 2 ∧ K x = valOf n (countsOf n x) := by
  set L := Nat.digits 10 x
  set A := L.mergeSort fun a b => decide (a ≤ b)
  set B := L.mergeSort fun a b => decide (b ≤ a)
  have hpermA : A.Perm L := List.mergeSort_perm L _
  have hpermB : B.Perm L := List.mergeSort_perm L _
  have hltL : ∀ d ∈ L, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hltA : ∀ d ∈ A, d < 10 := fun d hd => hltL d (hpermA.subset hd)
  have hltB : ∀ d ∈ B, d < 10 := fun d hd => hltL d (hpermB.subset hd)
  have hsortA : List.Pairwise (· ≤ ·) A :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) L).imp (by simp)
  have hsortB : List.Pairwise (fun a b => b ≤ a) B :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) L).imp (by simp)
  set D := ofList A
  have hA : A = D.toAscList := eq_toAscList_of_sorted hsortA hltA
  have hofB : ofList B = D := by
    apply CVec.ext <;> simp [ofList, D, (hpermB.trans hpermA.symm).count_eq]
  have hB : B = D.toAscList.reverse := by
    rw [eq_toDescList_of_sorted hsortB hltB, hofB, toDescList_eq_reverse_toAscList]
  have hDsum : D.sum = n := by
    have := congrArg List.length hA
    rw [length_toAscList, hpermA.length_eq, hlen] at this
    exact this.symm
  have hdiff_lt : ∀ d ∈ diffSeq (n / 2) A, d < 0 + 10 := by
    intro d hd
    unfold diffSeq at hd
    rw [List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩
    rw [hA]
    have := toAscList_getD_lt_ten D (D.toAscList.length - 1 - i)
    omega
  have hcsum : (countsOf n x).sum = n / 2 := by
    unfold countsOf
    rw [sum_ofList_of_lt_ten hdiff_lt]
    simp [diffSeq]
  refine ⟨hcsum, ?_⟩
  unfold K valOf countsOf
  change Nat.ofDigits 10 A - Nat.ofDigits 10 B =
    ∑ i ∈ Finset.range (n / 2), (ofList (diffSeq (n / 2) A)).toDescList.getD i 0 *
      (10 ^ (n - 1 - i) - 10 ^ i)
  rw [hA, hB, ofDigits_sub_reverse_toAscList D, hDsum]
  have hdiff_eq : diffSeq (n / 2) D.toAscList = (ofList (diffSeq (n / 2) D.toAscList)).toDescList := by
    apply eq_toDescList_of_sorted
    · rw [← hDsum]; exact pairwise_ge_diffSeq D (by omega)
    · rw [← hA]; exact hdiff_lt
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← hdiff_eq]
  unfold diffSeq
  rw [length_toAscList, hDsum]
  unfold List.getD
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl
end CVec
end A164736
namespace A164736
private lemma minimalPeriod_eq_five_iff {α : Type*} (f : α → α) (x : α) :
    Function.minimalPeriod f x = 5 ↔ f^[5] x = x ∧ f x ≠ x := by
  constructor
  · intro h
    have hp : Function.IsPeriodicPt f 5 x := h ▸ Function.isPeriodicPt_minimalPeriod f x
    refine ⟨hp, fun h1 => ?_⟩
    have hp1 : Function.IsPeriodicPt f 1 x := h1
    have hdvd : Function.minimalPeriod f x = 1 := Nat.dvd_one.mp hp1.minimalPeriod_dvd
    omega
  · rintro ⟨h5, h1⟩
    have hp : Function.IsPeriodicPt f 5 x := h5
    have hdvd : Function.minimalPeriod f x ∣ 5 := hp.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod f x := hp.minimalPeriod_pos (by decide)
    have hle : Function.minimalPeriod f x ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : Function.minimalPeriod f x ≠ 1 := by
      intro he1
      have hp1 : Function.IsPeriodicPt f 1 x := he1 ▸ Function.isPeriodicPt_minimalPeriod f x
      exact h1 hp1
    set d := Function.minimalPeriod f x
    interval_cases d
    · contradiction
    · exfalso; revert hdvd; decide
    · exfalso; revert hdvd; decide
    · exfalso; revert hdvd; decide
    · rfl
namespace CVec
private def isValidCVec (v : CVec) : Prop :=
  0 < v.posSum ∧ ¬(v.posSum = 1 ∧ v.dMax = 1)
private instance : DecidablePred isValidCVec := fun v => by
  unfold isValidCVec; infer_instance
private lemma toDescList_eq_toPosDescList_append (v : CVec) :
    v.toDescList = v.toPosDescList ++ List.replicate v.c0 0 := by
  simp [toDescList, toPosDescList, List.append_assoc]
private lemma count_toPosDescList (v : CVec) {k : ℕ} (hk1 : 1 ≤ k) :
    v.toPosDescList.count k = v.get k := by
  have h1 : v.toDescList.count k = v.get k := by
    rw [toDescList_eq_reverse_toAscList, List.count_reverse, count_toAscList]
  rw [toDescList_eq_toPosDescList_append, List.count_append, List.count_replicate] at h1
  have h0 : (0 == k) = false := beq_false_of_ne (by omega)
  rw [h0] at h1
  simpa using h1
private lemma mem_toPosDescList_bounds {v : CVec} {x : ℕ} (hx : x ∈ v.toPosDescList) :
    1 ≤ x ∧ x ≤ 9 := by
  unfold toPosDescList at hx
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
private lemma pairwise_ge_toPosDescList (v : CVec) :
    List.Pairwise (fun a b => b ≤ a) v.toPosDescList := by
  have hrev : List.Pairwise (fun a b => b ≤ a) v.toAscList.reverse :=
    List.pairwise_reverse.mpr (pairwise_le_toAscList v)
  rw [← toDescList_eq_reverse_toAscList, toDescList_eq_toPosDescList_append] at hrev
  exact (List.pairwise_append.mp hrev).1
private lemma head_toPosDescList {v : CVec} (hpos : 0 < v.posSum) :
    v.toPosDescList = v.dMax :: v.toPosDescList.tail := by
  have hlen : v.toPosDescList.length = v.posSum := length_toPosDescList v
  cases hP : v.toPosDescList with
  | nil => rw [hP] at hlen; simp at hlen; omega
  | cons a t =>
    simp only [List.tail_cons, List.cons.injEq, and_true]
    have ha_mem : a ∈ v.toPosDescList := by rw [hP]; simp
    have ⟨ha1, ha9⟩ := mem_toPosDescList_bounds ha_mem
    have ha_cnt : 0 < v.get a := by
      rw [← count_toPosDescList v ha1]
      exact List.count_pos_iff.mpr ha_mem
    have ha_le : a ≤ v.dMax := by
      by_contra hgt
      have := get_eq_zero_of_gt_dMax ha9 (Nat.lt_of_not_ge hgt)
      omega
    have hdx_mem : v.dMax ∈ a :: t := by
      rw [← hP, ← List.count_pos_iff, count_toPosDescList v (dMax_bounds v).1]
      exact dMax_pos hpos
    have hpw := pairwise_ge_toPosDescList v
    rw [hP, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hdx_mem with rfl | ht
    · rfl
    · have := hpw.1 v.dMax ht; omega
private lemma reverse_toPosDescList {v : CVec} (hpos : 0 < v.posSum) :
    v.toPosDescList.reverse = v.dMin :: v.toPosDescList.dropLast.reverse := by
  have hlen : v.toPosDescList.length = v.posSum := length_toPosDescList v
  have hne : v.toPosDescList ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
  have hdl := List.dropLast_append_getLast hne
  set b := v.toPosDescList.getLast hne
  have hrev_eq : v.toPosDescList.reverse = b :: v.toPosDescList.dropLast.reverse := by
    conv_lhs => rw [← hdl]
    simp
  rw [hrev_eq]
  simp only [List.cons.injEq, and_true]
  have hb_mem : b ∈ v.toPosDescList := List.getLast_mem hne
  have ⟨hb1, _⟩ := mem_toPosDescList_bounds hb_mem
  have hb_cnt : 0 < v.get b := by
    rw [← count_toPosDescList v hb1]
    exact List.count_pos_iff.mpr hb_mem
  have hdm_le : v.dMin ≤ b := by
    by_contra hlt
    have := get_eq_zero_of_lt_dMin hb1 (Nat.lt_of_not_ge hlt)
    omega
  have hdm_mem : v.dMin ∈ b :: v.toPosDescList.dropLast.reverse := by
    rw [← hrev_eq, List.mem_reverse, ← List.count_pos_iff, count_toPosDescList v (dMin_bounds v).1]
    exact dMin_pos hpos
  have hpw : List.Pairwise (· ≤ ·) (b :: v.toPosDescList.dropLast.reverse) := by
    rw [← hrev_eq, List.pairwise_reverse]
    exact pairwise_ge_toPosDescList v
  rw [List.pairwise_cons] at hpw
  rcases List.mem_cons.mp hdm_mem with heq | ht
  · exact heq.symm
  · have := hpw.1 v.dMin ht; omega
private lemma ofDigits_append_ten (A B : List ℕ) :
    Nat.ofDigits 10 (A ++ B) = Nat.ofDigits 10 A + 10 ^ A.length * Nat.ofDigits 10 B := by
  induction A with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']
    ring
private lemma ofDigits_lt_pow {L : List ℕ} (hlt : ∀ d ∈ L, d < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have ha : a < 10 := hlt a (by simp)
    have ht : Nat.ofDigits 10 t < 10 ^ t.length := ih (fun d hd => hlt d (by simp [hd]))
    omega
private lemma pow_pred_le_of_digits_len {n x : ℕ} (hn : 1 ≤ n) (hlen : (Nat.digits 10 x).length = n) :
    10 ^ (n - 1) ≤ x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hlen
    omega
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx0
  have hlast_ne : (Nat.digits 10 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hx0
  have hlast_pos : 1 ≤ (Nat.digits 10 x).getLast hne := by omega
  have hdl := (List.dropLast_append_getLast hne).symm
  have hx_eq : x = Nat.ofDigits 10 (Nat.digits 10 x) := (Nat.ofDigits_digits 10 x).symm
  rw [hx_eq, hdl, ofDigits_append_ten]
  have hdlen : (Nat.digits 10 x).dropLast.length = n - 1 := by
    rw [List.length_dropLast, hlen]
  rw [hdlen, Nat.ofDigits_singleton]
  have hmul : 10 ^ (n - 1) * 1 ≤ 10 ^ (n - 1) * (Nat.digits 10 x).getLast hne :=
    Nat.mul_le_mul_left _ hlast_pos
  omega
private lemma valOf_eq_posDesc_sum {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) :
    valOf n v = ∑ i ∈ Finset.range v.posSum, v.toPosDescList.getD i 0 * (10 ^ (n - 1 - i) - 10 ^ i) := by
  unfold valOf
  have hm : v.posSum ≤ n / 2 := by unfold sum posSum at *; omega
  have hsplit : n / 2 = v.posSum + (n / 2 - v.posSum) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (n / 2 - v.posSum),
      v.toDescList.getD (v.posSum + x) 0 * (10 ^ (n - 1 - (v.posSum + x)) - 10 ^ (v.posSum + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    have hget : v.toDescList.getD (v.posSum + x) 0 = 0 := by
      rw [toDescList_eq_toPosDescList_append]
      unfold List.getD
      rw [List.getElem?_append_right (by rw [length_toPosDescList]; omega), List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hget, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [toDescList_eq_toPosDescList_append]
  unfold List.getD
  rw [List.getElem?_append_left (by rw [length_toPosDescList]; exact hi)]
private lemma digits_valOf_len_ne_of_invalid {n : ℕ} {v : CVec} (hn : 1 ≤ n)
    (hsum : v.sum = n / 2) (hinv : ¬isValidCVec v) :
    (Nat.digits 10 (valOf n v)).length ≠ n := by
  intro hlen
  have hge := pow_pred_le_of_digits_len hn hlen
  unfold isValidCVec at hinv
  rcases Nat.eq_zero_or_pos v.posSum with h0 | hpos
  · rw [valOf_eq_posDesc_sum hsum, h0] at hge
    simp at hge
  · have h1 : v.posSum = 1 ∧ v.dMax = 1 := by tauto
    rcases h1 with ⟨hp1, hdx1⟩
    have hhead := head_toPosDescList hpos
    have htl_len : v.toPosDescList.tail.length = 0 := by
      rw [List.length_tail, length_toPosDescList, hp1]
    have htl_nil : v.toPosDescList.tail = [] := List.eq_nil_of_length_eq_zero htl_len
    rw [hdx1, htl_nil] at hhead
    rw [valOf_eq_posDesc_sum hsum, hp1, Finset.sum_range_one, hhead] at hge
    simp only [List.getD_cons_zero, one_mul, pow_zero, Nat.sub_zero] at hge
    have : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ 10 (by decide)
    omega
private def explicitDigits (p : ℕ) (v : CVec) : List ℕ :=
  ([10 - v.dMax] ++ v.toPosDescList.tail.map (9 - ·)) ++
    List.replicate (2 * v.c0 + p) 9 ++
    ([v.dMin - 1] ++ v.toPosDescList.dropLast.reverse)
private lemma ofDigits_nine_sub_map {t : List ℕ} (ht : ∀ x ∈ t, x ≤ 9) :
    Nat.ofDigits 10 (t.map (9 - ·)) + Nat.ofDigits 10 t = 10 ^ t.length - 1 := by
  induction t with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    have ha : a ≤ 9 := ht a (by simp)
    have hs := ih (fun x hx => ht x (by simp [hx]))
    have hpow : 1 ≤ 10 ^ s.length := Nat.one_le_pow _ 10 (by decide)
    omega
private lemma ofDigits_explicitDigits {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) (hpos : 0 < v.posSum) :
    Nat.ofDigits 10 (explicitDigits (n % 2) v) = valOf n v := by
  set p := n % 2
  set m' := v.posSum
  set k0 := 2 * v.c0 + p
  have hn_eq : n = 2 * m' + k0 := by
    have : v.sum = v.c0 + m' := by dsimp only [m']; unfold sum posSum; omega
    omega
  set P := v.toPosDescList
  have hPlen : P.length = m' := length_toPosDescList v
  have hPhead : P = v.dMax :: P.tail := head_toPosDescList hpos
  have hPrev : P.reverse = v.dMin :: P.dropLast.reverse := reverse_toPosDescList hpos
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have htail_le : ∀ x ∈ P.tail, x ≤ 9 := by
    intro x hx
    have hxP : x ∈ P := by rw [hPhead]; exact List.mem_cons_of_mem _ hx
    exact (mem_toPosDescList_bounds hxP).2
  have hlow : Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·)) + Nat.ofDigits 10 P = 10 ^ m' := by
    have h1 := ofDigits_nine_sub_map htail_le
    have htl_len : P.tail.length = m' - 1 := by rw [List.length_tail, hPlen]
    rw [htl_len] at h1
    have hP_ofd : Nat.ofDigits 10 P = v.dMax + 10 * Nat.ofDigits 10 P.tail := by
      conv_lhs => rw [hPhead]
      rw [Nat.ofDigits_cons]
    have hL_ofd : Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·)) =
        (10 - v.dMax) + 10 * Nat.ofDigits 10 (P.tail.map (9 - ·)) := by
      rw [List.singleton_append, Nat.ofDigits_cons]
    have hm'_succ : m' = (m' - 1) + 1 := by omega
    have hpow : 1 ≤ 10 ^ (m' - 1) := Nat.one_le_pow _ 10 (by decide)
    have hpow_succ : 10 ^ m' = 10 * 10 ^ (m' - 1) := by conv_lhs => rw [hm'_succ, pow_succ']
    omega
  have hhigh : Nat.ofDigits 10 ([v.dMin - 1] ++ P.dropLast.reverse) + 1 = Nat.ofDigits 10 P.reverse := by
    rw [List.singleton_append, hPrev, Nat.ofDigits_cons, Nat.ofDigits_cons]
    omega
  unfold explicitDigits
  rw [ofDigits_append_ten, ofDigits_append_ten]
  have hlen1 : ([10 - v.dMax] ++ P.tail.map (9 - ·)).length = m' := by
    simp [hPlen]; omega
  have hlen2 : (([10 - v.dMax] ++ P.tail.map (9 - ·)) ++ List.replicate k0 9).length = m' + k0 := by
    rw [List.length_append, hlen1, List.length_replicate]
  change Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·)) +
      10 ^ ([10 - v.dMax] ++ P.tail.map (9 - ·)).length * Nat.ofDigits 10 (List.replicate k0 9) +
      10 ^ (([10 - v.dMax] ++ P.tail.map (9 - ·)) ++ List.replicate k0 9).length *
        Nat.ofDigits 10 ([v.dMin - 1] ++ P.dropLast.reverse) = valOf n v
  rw [hlen1, hlen2, ofDigits_replicate_nine]
  set A_val : ℕ := Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·))
  set B_val : ℕ := Nat.ofDigits 10 ([v.dMin - 1] ++ P.dropLast.reverse)
  set P_val : ℕ := Nat.ofDigits 10 P
  set R_val : ℕ := Nat.ofDigits 10 P.reverse
  have hk0_pow : 1 ≤ 10 ^ k0 := Nat.one_le_pow _ 10 (by decide)
  have hz_lhs : ((A_val + 10 ^ m' * (10 ^ k0 - 1) + 10 ^ (m' + k0) * B_val : ℕ) : ℤ) =
      (10 : ℤ) ^ (m' + k0) * (R_val : ℤ) - (P_val : ℤ) := by
    have hl1 : (A_val : ℤ) + (P_val : ℤ) = ((10 ^ m' : ℕ) : ℤ) := by exact_mod_cast hlow
    have hh1 : (B_val : ℤ) + 1 = (R_val : ℤ) := by exact_mod_cast hhigh
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk0_pow, Nat.cast_one]
    have hpow_m : ((10 ^ m' : ℕ) : ℤ) = (10 : ℤ) ^ m' := by push_cast; rfl
    have hpow_k : ((10 ^ k0 : ℕ) : ℤ) = (10 : ℤ) ^ k0 := by push_cast; rfl
    have hpow_mk : ((10 ^ (m' + k0) : ℕ) : ℤ) = (10 : ℤ) ^ m' * (10 : ℤ) ^ k0 := by
      push_cast; exact pow_add 10 m' k0
    rw [hpow_m] at hl1 ⊢
    rw [hpow_k, hpow_mk, pow_add]
    linear_combination hl1 + (10 : ℤ) ^ m' * (10 : ℤ) ^ k0 * hh1
  rw [valOf_eq_posDesc_sum hsum]
  have hz_rhs : ((∑ i ∈ Finset.range m', P.getD i 0 * (10 ^ (n - 1 - i) - 10 ^ i) : ℕ) : ℤ) =
      (10 : ℤ) ^ (m' + k0) * (R_val : ℤ) - (P_val : ℤ) := by
    dsimp only [R_val, P_val]
    rw [ofDigits_eq_sum P.reverse, ofDigits_eq_sum P, List.length_reverse, hPlen]
    push_cast
    have href : ∑ i ∈ Finset.range m', (P.reverse.getD i 0 : ℤ) * (10 : ℤ) ^ i =
        ∑ i ∈ Finset.range m', (P.getD i 0 : ℤ) * (10 : ℤ) ^ (m' - 1 - i) := by
      conv_lhs => rw [← Finset.sum_range_reflect (fun j => (P.reverse.getD j 0 : ℤ) * (10 : ℤ) ^ j) m']
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [getD_reverse (by rw [hPlen]; omega), hPlen, show m' - 1 - (m' - 1 - i) = i by omega]
    rw [href, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpow_le : 10 ^ i ≤ 10 ^ (n - 1 - i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.cast_sub hpow_le]
    push_cast
    have hexp : (m' + k0) + (m' - 1 - i) = n - 1 - i := by omega
    rw [← hexp, pow_add]
    ring
  exact Int.ofNat.inj (hz_lhs.trans hz_rhs.symm)
private lemma getLast_eq_of_eq {X Y : List ℕ} (h : X = Y) (hX : X ≠ []) (hY : Y ≠ []) :
    X.getLast hX = Y.getLast hY := by
  subst h; rfl
private lemma getLast_append_right {A B : List ℕ} (hB : B ≠ []) (hAB : A ++ B ≠ []) :
    (A ++ B).getLast hAB = B.getLast hB := by
  induction A with
  | nil => rfl
  | cons a t ih =>
    have htB : t ++ B ≠ [] := by simp [hB]
    exact (List.getLast_cons htB).trans (ih htB)
private lemma getLast_explicitDigits_ne_zero {p : ℕ} {v : CVec} (hval : isValidCVec v)
    (hne : explicitDigits p v ≠ []) :
    (explicitDigits p v).getLast hne ≠ 0 := by
  obtain ⟨hpos, hnot11⟩ := hval
  let L := ([10 - v.dMax] ++ v.toPosDescList.tail.map (9 - ·)) ++ List.replicate (2 * v.c0 + p) 9
  let R := [v.dMin - 1] ++ v.toPosDescList.dropLast.reverse
  have hRne : R ≠ [] := by simp [R]
  have hLRne : L ++ R ≠ [] := by simp [R]
  have hgl : (explicitDigits p v).getLast hne = R.getLast hRne :=
    (getLast_eq_of_eq rfl hne hLRne).trans (getLast_append_right hRne hLRne)
  rw [hgl]
  rcases v.toPosDescList.dropLast.reverse.eq_nil_or_concat with hnil | ⟨pref, last, hcat⟩
  · have hR_sin : R = [v.dMin - 1] := by simp [R, hnil]
    have hRgl : R.getLast hRne = v.dMin - 1 :=
      getLast_eq_of_eq hR_sin hRne (by simp)
    rw [hRgl]
    have hdl_len : v.toPosDescList.dropLast.length = 0 := by
      have := congrArg List.length hnil
      simpa using this
    rw [List.length_dropLast, length_toPosDescList] at hdl_len
    have hp1 : v.posSum = 1 := by omega
    have hdx_ge2 : 2 ≤ v.dMax := by
      have := (dMax_bounds v).1
      by_contra hlt; exact hnot11 ⟨hp1, by omega⟩
    have hP1 := head_toPosDescList hpos
    have htl_nil : v.toPosDescList.tail = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_tail, length_toPosDescList, hp1])
    rw [htl_nil] at hP1
    have hPrev := reverse_toPosDescList hpos
    rw [hP1] at hPrev
    simp at hPrev
    omega
  · have hmem_last : last ∈ v.toPosDescList.dropLast.reverse := by
      rw [hcat]; simp
    have hxP : last ∈ v.toPosDescList := List.dropLast_subset _ (List.mem_reverse.mp hmem_last)
    have ⟨hlast1, _⟩ := mem_toPosDescList_bounds hxP
    have hR_eq : R = ([v.dMin - 1] ++ pref) ++ [last] := by
      simp [R, hcat]
    have hcat_ne : ([v.dMin - 1] ++ pref) ++ [last] ≠ [] := by simp
    have hRgl : R.getLast hRne = last :=
      (getLast_eq_of_eq hR_eq hRne hcat_ne).trans (getLast_append_right (by simp) hcat_ne)
    rw [hRgl]
    omega
private lemma digits_valOf_eq_explicitDigits {n : ℕ} {v : CVec}
    (hsum : v.sum = n / 2) (hval : isValidCVec v) :
    Nat.digits 10 (valOf n v) = explicitDigits (n % 2) v := by
  have hpos : 0 < v.posSum := hval.1
  rw [← ofDigits_explicitDigits hsum hpos]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    unfold explicitDigits at hd
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_replicate,
      List.mem_reverse] at hd
    have ⟨hdx1, _⟩ := dMax_bounds v
    have ⟨_, hdm9⟩ := dMin_bounds v
    rcases hd with ((rfl | ⟨x, hx, rfl⟩) | ⟨_, rfl⟩) | (rfl | hx)
    · omega
    · have hxP : x ∈ v.toPosDescList := by
        rw [head_toPosDescList hpos]; exact List.mem_cons_of_mem _ hx
      have := mem_toPosDescList_bounds hxP; omega
    · decide
    · omega
    · have hdP : d ∈ v.toPosDescList := List.dropLast_subset _ hx
      have := mem_toPosDescList_bounds hdP; omega
  · exact fun hne => getLast_explicitDigits_ne_zero hval hne
private lemma length_explicitDigits {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) (hpos : 0 < v.posSum) :
    (explicitDigits (n % 2) v).length = n := by
  unfold explicitDigits
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_tail,
    List.length_replicate, List.length_reverse, List.length_dropLast, length_toPosDescList]
  have : v.sum = v.c0 + v.posSum := by unfold sum posSum; omega
  omega
private lemma count_nine_sub_map {L : List ℕ} (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 9) {d : ℕ} (hd : d ≤ 9) :
    (L.map (9 - ·)).count d = L.count (9 - d) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    have ⟨ha1, ha9⟩ := hL a (by simp)
    have iht := ih (fun x hx => hL x (by simp [hx]))
    rw [iht]
    split_ifs <;> omega
private lemma ofList_explicitDigits {p : ℕ} {v : CVec} (hval : isValidCVec v) :
    ofList (explicitDigits p v) = digitCounts p v := by
  obtain ⟨hpos, _⟩ := hval
  have hPhead : v.toPosDescList = v.dMax :: v.toPosDescList.tail := head_toPosDescList hpos
  have hPrev : v.toPosDescList.reverse = v.dMin :: v.toPosDescList.dropLast.reverse :=
    reverse_toPosDescList hpos
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have hcnt_tail : ∀ k, 1 ≤ k →
      v.toPosDescList.tail.count k = v.get k - (if v.dMax = k then 1 else 0) := by
    intro k hk1
    have h1 := congrArg (fun L => L.count k) hPhead
    simp only [count_toPosDescList v hk1, List.count_cons, beq_iff_eq] at h1
    omega
  have hcnt_dl : ∀ k, 1 ≤ k →
      v.toPosDescList.dropLast.reverse.count k = v.get k - (if v.dMin = k then 1 else 0) := by
    intro k hk1
    have h1 := congrArg (fun L => L.count k) hPrev
    simp only [List.count_reverse, count_toPosDescList v hk1, List.count_cons, beq_iff_eq] at h1
    rw [List.count_reverse]
    omega
  have htail_bds : ∀ x ∈ v.toPosDescList.tail, 1 ≤ x ∧ x ≤ 9 := by
    intro x hx
    have hxP : x ∈ v.toPosDescList := by rw [hPhead]; exact List.mem_cons_of_mem _ hx
    exact mem_toPosDescList_bounds hxP
  have hcnt_rep : ∀ d, (List.replicate (2 * v.c0 + p) 9).count d = if 9 = d then 2 * v.c0 + p else 0 := by
    intro d; rw [List.count_replicate]; simp [beq_iff_eq]
  have hcnt_dl0 : v.toPosDescList.dropLast.reverse.count 0 = 0 := by
    rw [List.count_eq_zero]
    intro h0
    have hxP : 0 ∈ v.toPosDescList := List.dropLast_subset _ (List.mem_reverse.mp h0)
    have := (mem_toPosDescList_bounds hxP).1; omega
  have hcnt_tail0 : v.toPosDescList.tail.count 0 = 0 := by
    rw [List.count_eq_zero]
    intro h0
    have hxP : 0 ∈ v.toPosDescList := by rw [hPhead]; exact List.mem_cons_of_mem _ h0
    have := (mem_toPosDescList_bounds hxP).1; omega
  have hc : ∀ d ≤ 9, (explicitDigits p v).count d =
      (if 10 - v.dMax = d then 1 else 0) + v.toPosDescList.tail.count (9 - d) +
      (if 9 = d then 2 * v.c0 + p else 0) +
      (if v.dMin - 1 = d then 1 else 0) + v.toPosDescList.dropLast.reverse.count d := by
    intro d hd9
    unfold explicitDigits
    simp only [List.count_append, List.count_singleton, beq_iff_eq,
      count_nine_sub_map htail_bds hd9, hcnt_rep d]
    omega
  apply CVec.ext
  · change (explicitDigits p v).count 0 = _; rw [hc 0 (by decide), hcnt_tail 9 (by decide), hcnt_dl0]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show 10 - dx ≠ 0 by omega), if_neg (show (9 : ℕ) ≠ 0 by decide),
      show (dm - 1 = 0) ↔ (dm = 1) by omega]; omega
  · change (explicitDigits p v).count 1 = _; rw [hc 1 (by decide), hcnt_tail 8 (by decide), hcnt_dl 1 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 1 by decide), show (10 - dx = 1) ↔ (dx = 9) by omega,
      show (dm - 1 = 1) ↔ (dm = 2) by omega]; omega
  · change (explicitDigits p v).count 2 = _; rw [hc 2 (by decide), hcnt_tail 7 (by decide), hcnt_dl 2 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 2 by decide), show (10 - dx = 2) ↔ (dx = 8) by omega,
      show (dm - 1 = 2) ↔ (dm = 3) by omega]; omega
  · change (explicitDigits p v).count 3 = _; rw [hc 3 (by decide), hcnt_tail 6 (by decide), hcnt_dl 3 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 3 by decide), show (10 - dx = 3) ↔ (dx = 7) by omega,
      show (dm - 1 = 3) ↔ (dm = 4) by omega]; omega
  · change (explicitDigits p v).count 4 = _; rw [hc 4 (by decide), hcnt_tail 5 (by decide), hcnt_dl 4 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 4 by decide), show (10 - dx = 4) ↔ (dx = 6) by omega,
      show (dm - 1 = 4) ↔ (dm = 5) by omega]; omega
  · change (explicitDigits p v).count 5 = _; rw [hc 5 (by decide), hcnt_tail 4 (by decide), hcnt_dl 5 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 5 by decide), show (10 - dx = 5) ↔ (dx = 5) by omega,
      show (dm - 1 = 5) ↔ (dm = 6) by omega]; omega
  · change (explicitDigits p v).count 6 = _; rw [hc 6 (by decide), hcnt_tail 3 (by decide), hcnt_dl 6 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 6 by decide), show (10 - dx = 6) ↔ (dx = 4) by omega,
      show (dm - 1 = 6) ↔ (dm = 7) by omega]; omega
  · change (explicitDigits p v).count 7 = _; rw [hc 7 (by decide), hcnt_tail 2 (by decide), hcnt_dl 7 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 7 by decide), show (10 - dx = 7) ↔ (dx = 3) by omega,
      show (dm - 1 = 7) ↔ (dm = 8) by omega]; omega
  · change (explicitDigits p v).count 8 = _; rw [hc 8 (by decide), hcnt_tail 1 (by decide), hcnt_dl 8 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 8 by decide), show (10 - dx = 8) ↔ (dx = 2) by omega,
      show (dm - 1 = 8) ↔ (dm = 9) by omega]; omega
  · change (explicitDigits p v).count 9 = _; rw [hc 9 (by decide), hcnt_tail0, hcnt_dl 9 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [ite_true, if_neg (show dm - 1 ≠ 9 by omega),
      show (10 - dx = 9) ↔ (dx = 1) by omega]; omega
private theorem valOf_valid_bridge {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) (hval : isValidCVec v) :
    (Nat.digits 10 (valOf n v)).length = n ∧
      valOf n v < 10 ^ n ∧
      countsOf n (valOf n v) = nextCVec (n % 2) v := by
  have hdig := digits_valOf_eq_explicitDigits hsum hval
  have hlen : (Nat.digits 10 (valOf n v)).length = n := by
    rw [hdig, length_explicitDigits hsum hval.1]
  have hlt_pow : valOf n v < 10 ^ n := by
    have h1 := ofDigits_lt_pow (L := Nat.digits 10 (valOf n v))
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    rw [Nat.ofDigits_digits, hlen] at h1
    exact h1
  refine ⟨hlen, hlt_pow, ?_⟩
  unfold countsOf nextCVec
  set E := explicitDigits (n % 2) v
  rw [hdig, ← hsum]
  set A := E.mergeSort fun a b => decide (a ≤ b)
  have hperm : A.Perm E := List.mergeSort_perm E _
  have hsort : List.Pairwise (· ≤ ·) A :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) E).imp (by simp)
  have hltA : ∀ d ∈ A, d < 10 := by
    intro d hd
    have hdE : d ∈ Nat.digits 10 (valOf n v) := by rw [hdig]; exact hperm.subset hd
    exact Nat.digits_lt_base (by decide) hdE
  have hofA : ofList A = digitCounts (n % 2) v := by
    have h1 : ofList A = ofList E := by apply CVec.ext <;> simp [ofList, hperm.count_eq]
    rw [h1, ofList_explicitDigits hval]
  have hA : A = (digitCounts (n % 2) v).toAscList := by
    rw [eq_toAscList_of_sorted hsort hltA, hofA]
  rw [hA]
  apply ofList_diffSeq_toAscList
  rw [sum_digitCounts hval.1]
  omega
private lemma sum_pairDiffCVec {m : ℕ} {D : CVec} (hm : 2 * m ≤ D.sum) :
    (pairDiffCVec m D).sum = m := by
  rw [← ofList_diffSeq_toAscList D hm]
  have hlt : ∀ d ∈ diffSeq m D.toAscList, d < 10 := by
    intro d hd
    unfold diffSeq at hd
    rw [List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩
    have := toAscList_getD_lt_ten D (D.toAscList.length - 1 - i)
    omega
  rw [sum_ofList_of_lt_ten hlt]
  simp [diffSeq]
private lemma sum_nextCVec {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    (nextCVec p v).sum = v.sum := by
  unfold nextCVec
  apply sum_pairDiffCVec
  rw [sum_digitCounts hpos]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a164736.R1.lean#L3577-L3625 (via LTS Wiki)
private def fnM (v : ℕ → ℕ) : ℕ := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
private def fnPos (v : ℕ → ℕ) : ℕ := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
private def fnDMin (v : ℕ → ℕ) : ℕ := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
  if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
private def fnDMax (v : ℕ → ℕ) : ℕ := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
  if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
private def fnValid (v : ℕ → ℕ) : Prop := 0 < fnPos v ∧ ¬(fnPos v = 1 ∧ fnDMax v = 1)
private def fnDc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let dm := fnDMin v; let dx := fnDMax v; let e (q r : ℕ) := if q = r then 1 else 0
  if d = 0 then (v 9 - e dx 9) + e dm 1
  else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
  else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
private def fnNext (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (fnDc p v k) k
  if d < 10 then ((List.range (fnM v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0
private lemma get_ge_ten (v : CVec) : ∀ d ≥ 10, v.get d = 0 := by
  intro d hd; match d, hd with | _ + 10, _ => rfl
private lemma get_inj {a b : CVec} (h : a.get = b.get) : a = b := by
  apply CVec.ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 8
  · exact congrFun h 9
private lemma fnDc_get (p : ℕ) (v : CVec) : fnDc p v.get = (digitCounts p v).get := by
  funext d
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl
private lemma flatMap_dc_eq_toAscList (D : CVec) :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (D.get k) k) = D.toAscList := by
  simp [toAscList, get, List.append_assoc]
private lemma ofList_get (L : List ℕ) (d : ℕ) :
    (ofList L).get d = if d < 10 then L.count d else 0 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl
private lemma fnNext_get {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    fnNext p v.get = (nextCVec p v).get := by
  have hm : 2 * v.sum ≤ (digitCounts p v).sum := by rw [sum_digitCounts hpos]; omega
  have hof := ofList_diffSeq_toAscList (digitCounts p v) hm
  unfold fnNext nextCVec
  rw [fnDc_get, flatMap_dc_eq_toAscList, ← hof]
  funext d
  rw [ofList_get]
  rfl

open NS1

private def project (v : CVec) : qE := ![v.c1,v.c2,v.c3,v.c4,v.c5,v.c6,v.c7,v.c8,v.c9]

private lemma project_ok {v : CVec} {n p : ℕ} (hp : p < 2) (hn : 2*v.sum + p = n) (hv : isValidCVec v) :
    qO n (project v) := by
  refine ⟨hv.1, ?_, ?_⟩
  · change 2*v.posSum ≤ n
    unfold posSum
    unfold sum at hn
    omega
  · rintro ⟨hp,he⟩
    change v.posSum = 1 at hp
    change v.c1 = 1 at he
    apply hv.2
    refine ⟨hp, ?_⟩
    unfold posSum at hp
    unfold dMax
    split_ifs <;> omega

private lemma pad_zero (l : List ℕ) (m j : ℕ) :
    (l ++ List.replicate m 0).getD j 0 = l.getD j 0 := by
  induction l generalizing j with
  | nil =>
    simp only [List.nil_append, List.getD, List.getElem?_replicate]
    split <;> rfl
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ i => exact ih i

private lemma value_project (v : CVec) (n : ℕ) (hn : v.sum = n/2) :
    valOf n v = zS n (project v) := by
  unfold valOf zS
  have h : v.toDescList = qN (project v) ++ List.replicate v.c0 0 := rfl
  simp_rw [h, pad_zero]
  symm
  apply Finset.sum_subset
  · apply Finset.range_mono
    rw [wD]
    change v.posSum ≤ n/2
    unfold sum at hn
    unfold posSum
    omega
  · intro i _ hi
    simp only [Finset.mem_range,not_lt] at hi
    simp [List.getD, List.getElem?_eq_none hi]

private lemma project_step {v : CVec} {n p : ℕ} (hp : p < 2) (hn : 2*v.sum + p = n) (hv : isValidCVec v) :
    project (nextCVec p v) = qB n (project v) := by
  have hn' : v.sum = n/2 := by omega
  have hb := valOf_valid_bridge hn' hv
  have hh := hb.2.2
  rw [show n%2 = p by omega] at hh
  rw [← hh, ← zY (project_ok hp hn hv), ← value_project v n hn']
  have hl : (ds (valOf n v)).length = n := (vg _).trans hb.1
  have he : diffSeq (n/2) (ds (valOf n v)) = zf n (ds (valOf n v)) := by
    unfold diffSeq zf
    rw [hl]
  change project (ofList (diffSeq (n/2) (ds (valOf n v)))) = _
  rw [he]
  funext i
  fin_cases i <;> rfl

private lemma project_inj {a b : CVec} (hs : 2*a.sum = 2*b.sum)
    (eq : project a = project b) : a = b := by
  have h := congrArg qA eq
  change a.posSum = b.posSum at h
  unfold sum at hs
  unfold posSum at h
  apply CVec.ext
  · omega
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact congrFun eq 2
  · exact congrFun eq 3
  · exact congrFun eq 4
  · exact congrFun eq 5
  · exact congrFun eq 6
  · exact congrFun eq 7
  · exact congrFun eq 8

set_option maxHeartbeats 800000 in
private lemma translate (p : ℕ) (hp2 : p < 2) (u : ℕ → ℕ) (hu : ∀ d ≥ 10, u d = 0)
    (h5 : (fnNext p)^[5] u = u)
    (hv : ∀ i < 5, fnValid ((fnNext p)^[i] u))
    (hne : fnNext p u ≠ u) :
    ∃ n c, qk n c ∧ ∀ i ≤ 5,
      n - 2*qA ((qB n)^[i] c) = 2*((fnNext p)^[i] u) 0 + p ∧
      ((qB n)^[i] c) 0 = ((fnNext p)^[i] u) 1 ∧ ((qB n)^[i] c) 8 = ((fnNext p)^[i] u) 9 ∧
      (i = 0 → ∀ j : Fin 9, c j = u (j.val+1)) := by
  let v : CVec := ⟨u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9⟩
  have h0 : v.get = u := by
    funext d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | d+10 => exact (hu _ (by omega)).symm
  let n := 2*v.sum+p
  let w := fun i => (nextCVec p)^[i] v
  have data : ∀ i ≤ 5, (w i).get = (fnNext p)^[i] u ∧
      2*(w i).sum+p = n ∧ project (w i) = (qB n)^[i] (project v) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h0,rfl,rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨hg,hs,hp⟩ := ih (by omega)
      have ht := hv i (by omega)
      rw [← hg] at ht
      have ht' : isValidCVec (w i) := ht
      have hw : w (i+1) = nextCVec p (w i) := Function.iterate_succ_apply' _ _ _
      rw [hw,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(fnNext_get ht'.1).symm.trans (congrArg (fnNext p) hg),
        by rw [sum_nextCVec ht'.1,hs], (project_step hp2 hs ht').trans (congrArg (qB n) hp)⟩
  refine ⟨n,project v,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hg,hs,hp⟩ := data i (by omega)
    have ht := hv i hi
    rw [← hg] at ht
    rw [← hp]
    exact project_ok hp2 hs ht
  · rw [← (data 5 le_rfl).2.2]
    exact congrArg project (get_inj ((data 5 le_rfl).1.trans (h5.trans h0.symm)))
  · intro he
    obtain ⟨hg,hs,hp⟩ := data 1 (by decide)
    have eq : project (w 1) = project v := hp.trans he
    have heq : w 1 = v := project_inj (Nat.add_right_cancel hs) eq
    exact hne (hg.symm.trans ((congrArg CVec.get heq).trans h0))
  · intro i hi
    obtain ⟨hg,hs,hp⟩ := data i hi
    rw [← hg,← hp]
    refine ⟨?_,rfl,rfl,?_⟩
    · change n - 2*(w i).posSum = 2*(w i).c0 + p
      unfold sum at hs
      unfold posSum
      omega
    · intro _ j
      fin_cases j <;> rfl

end CVec
end A164736

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L1245-L1569 (via LTS Wiki)
namespace NS2
open NS1
def jd (m:ℕ) : ℕ :=
  if m % 2=1 ∨ m=0 then 0
  else if m=2 then 1
  else if m=4 then 3
  else if m=6 then 5
  else 6
def qs (n:ℕ) : ℕ :=
  ∑ z ∈ Finset.Icc 1 (n / 9),jd (n - 9*z)
def zB (A B : ℕ → ℕ) : Prop :=
  A 0 ≤ A 1 ∧ A 1 ≤ A 2 ∧ A 2 ≤ A 3 ∧ A 3 ≤ A 4 ∧ A 4 ≤ A 5 ∧ A 5 ≤ A 6 ∧ A 6 ≤ A 7 ∧ A 7 ≤ A 8 ∧
  B 9 ≤ B 8 ∧ B 8 ≤ B 7 ∧ B 7 ≤ B 6 ∧ B 6 ≤ B 5 ∧ B 5 ≤ B 4 ∧ B 4 ≤ B 3 ∧ B 3 ≤ B 2 ∧ B 2 ≤ B 1 ∧
  A 0 ≤ B 9 ∧ B 9 ≤ A 1 ∧ A 1 ≤ B 8 ∧ B 8 ≤ A 2 ∧ A 2 ≤ B 7 ∧ B 7 ≤ A 3 ∧ A 3 ≤ B 6 ∧ B 6 ≤ A 4 ∧
  A 4 ≤ B 5
private lemma zX {x y z : ℕ} (h : x ≤ z) : min x y ≤ z:=le_trans (Nat.min_le_left x y) h
private lemma zo {x y z : ℕ} (h : y ≤ z) : min x y ≤ z:=le_trans (Nat.min_le_right x y) h
lemma kJ {A B : ℕ → ℕ} (h : zB A B) :
    qK A B 9=A 0 ∧
    qK A B 8=B 9 ∧
    qK A B 7=A 1 ∧
    qK A B 6=B 8 ∧
    qK A B 5=A 2 ∧
    qK A B 4=B 7 ∧
    qK A B 3=A 3 ∧
    qK A B 2=B 6 ∧
    qK A B 1=A 4:=by
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,
          hb8,hb7,hb6,hb5,hb4,hb3,hb2,hb1,
          c0,c1,c2,c3,c4,c5,c6,c7,c8⟩:=h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [qK];omega
  · simp only [qK];omega
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (zo (by omega)))
    · exact le_trans (by omega : A 1 ≤ min (A 1) (B 8)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zo (by omega)) (zo (by omega))))
    · exact le_trans (by omega : B 8 ≤ min (A 2) (B 8)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zo (by omega)) (zo (by omega)))))
    · exact le_trans (by omega : A 2 ≤ min (A 2) (B 7)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zX (by omega))
        (max_le (zo (by omega)) (max_le (zo (by omega)) (zo (by omega))))))
    · exact le_trans (by omega : B 7 ≤ min (A 3) (B 7))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zX (by omega))
        (max_le (zX (by omega)) (max_le (zo (by omega)) (max_le (zo (by omega)) (zo (by omega)))))))
    · exact le_trans (by omega : A 3 ≤ min (A 3) (B 6))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zX (by omega))
        (max_le (zX (by omega)) (max_le (zo (by omega)) (max_le (zo (by omega))
        (max_le (zo (by omega)) (zo (by omega))))))))
    · exact le_trans (by omega : B 6 ≤ min (A 4) (B 6))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
  · simp only [qK]
    apply le_antisymm
    · exact max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zX (by omega))
        (max_le (zX (by omega)) (max_le (zX (by omega)) (max_le (zo (by omega))
        (max_le (zo (by omega)) (max_le (zo (by omega)) (zo (by omega)))))))))
    · exact le_trans (by omega : A 4 ≤ min (A 4) (B 5))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
def zs : Fin 6 → ℕ:=![2,4,4,6,6,8]
def qn : Fin 6 → Fin 5 → qE
  | 0,0=>![0,1,1,1,0,0,0,2,0]
  | 0,1=>![0,1,0,1,0,1,1,1,0]
  | 0,2=>![0,1,0,1,1,1,0,1,0]
  | 0,3=>![1,1,0,1,0,1,0,1,0]
  | 0,4=>![0,1,0,1,0,2,0,0,1]
  | 1,0=>![0,1,1,1,1,0,0,2,0]
  | 1,1=>![1,1,0,1,0,1,1,1,0]
  | 1,2=>![0,1,0,1,1,2,0,0,1]
  | 1,3=>![1,1,1,1,0,0,0,2,0]
  | 1,4=>![0,1,0,1,0,2,1,0,1]
  | 2,0=>![0,1,1,1,0,0,1,2,0]
  | 2,1=>![0,1,0,1,1,1,1,1,0]
  | 2,2=>![1,1,0,1,1,1,0,1,0]
  | 2,3=>![1,1,0,1,0,2,0,0,1]
  | 2,4=>![0,1,1,1,0,1,0,1,1]
  | 3,0=>![1,1,1,1,0,0,1,2,0]
  | 3,1=>![0,1,0,1,1,2,1,0,1]
  | 3,2=>![1,1,1,1,1,0,0,2,0]
  | 3,3=>![1,1,0,1,0,2,1,0,1]
  | 3,4=>![0,1,1,1,1,1,0,1,1]
  | 4,0=>![0,1,1,1,1,0,1,2,0]
  | 4,1=>![1,1,0,1,1,1,1,1,0]
  | 4,2=>![1,1,0,1,1,2,0,0,1]
  | 4,3=>![1,1,1,1,0,1,0,1,1]
  | 4,4=>![0,1,1,1,0,1,1,1,1]
  | 5,0=>![1,1,1,1,1,0,1,2,0]
  | 5,1=>![1,1,0,1,1,2,1,0,1]
  | 5,2=>![1,1,1,1,1,1,0,1,1]
  | 5,3=>![1,1,1,1,0,1,1,1,1]
  | 5,4=>![0,1,1,1,1,1,1,1,1]
def qW (f : Fin 6) (p : Fin 5) (z t : ℕ) : qE :=
  fun i=>qn f p i +
    (if i.1=1 ∨ i.1=3 ∨ i.1=5 ∨ i.1=7 then z - 1 else 0) +
    (if i.1=2 then t else 0)
lemma wi (f : Fin 6) (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    2*qA (qW f p z t)+z=9*z+2*t+zs f:=by
  fin_cases f <;> fin_cases p <;>
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val] <;> dsimp <;> omega
lemma kj (f : Fin 6) (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qO (9*z+2*t+zs f) (qW f p z t):=by
  have hsum:=wi f p z t hz
  have h1 : 1 ≤ qW f p z t 1:=by
    fin_cases f <;> fin_cases p <;> simp [qW,qn]
  refine ⟨by unfold qA;omega,by omega,by unfold qA;omega⟩
lemma kF (c:qE) (h : 0 < c 1) :
    qf c=if 0 < c 0 then 1 else 2:=by
  unfold qf;split_ifs <;> rfl
lemma uw (c:qE) (h : 0 < c 8 ∨ 0 < c 7) :
    qV c=if 0 < c 8 then 9 else 8:=by
  unfold qV
  rcases h with h8 | h7
  · rw [if_pos h8,if_pos h8]
  · by_cases h8 : 0 < c 8
    · rw [if_pos h8,if_pos h8]
    · rw [if_neg h8,if_neg h8,if_pos h7]
lemma zu (f : Fin 6) (p : Fin 5) (z t : ℕ) :
    qf (qW f p z t)=if qn f p 0=1 then 1 else 2:=by
  have hc1 : 0 < qW f p z t 1:=by
    fin_cases f <;> fin_cases p <;> simp [qW,qn]
  rw [kF _ hc1]
  fin_cases f <;> fin_cases p <;> simp [qW,qn]
lemma zt (f : Fin 6) (p : Fin 5) (z t : ℕ) :
    qV (qW f p z t)=if qn f p 8=1 then 9 else 8:=by
  have hc78 : 0 < qW f p z t 8 ∨ 0 < qW f p z t 7:=by
    fin_cases f <;> fin_cases p <;> simp [qW,qn]
  rw [uw _ hc78]
  fin_cases f <;> fin_cases p <;> simp [qW,qn]
private lemma kS (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW 0 p z t)) (qU (9*z+2*t+zs 0) (qW 0 p z t)):=by
  have hdmin:=zu 0 p z t
  have hdmax:=zt 0 p z t
  fin_cases p <;> (
    unfold zB qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;omega)
private lemma kT (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW 1 p z t)) (qU (9*z+2*t+zs 1) (qW 1 p z t)):=by
  have hdmin:=zu 1 p z t
  have hdmax:=zt 1 p z t
  fin_cases p <;> (
    unfold zB qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;omega)
private lemma kR (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW 2 p z t)) (qU (9*z+2*t+zs 2) (qW 2 p z t)):=by
  have hdmin:=zu 2 p z t
  have hdmax:=zt 2 p z t
  fin_cases p <;> (
    unfold zB qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;omega)
private lemma kL (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW 3 p z t)) (qU (9*z+2*t+zs 3) (qW 3 p z t)):=by
  have hdmin:=zu 3 p z t
  have hdmax:=zt 3 p z t
  fin_cases p <;> (
    unfold zB qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;omega)
private lemma kP (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW 4 p z t)) (qU (9*z+2*t+zs 4) (qW 4 p z t)):=by
  have hdmin:=zu 4 p z t
  have hdmax:=zt 4 p z t
  fin_cases p <;> (
    unfold zB qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;omega)
private lemma kV (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW 5 p z t)) (qU (9*z+2*t+zs 5) (qW 5 p z t)):=by
  have hdmin:=zu 5 p z t
  have hdmax:=zt 5 p z t
  fin_cases p <;> (
    unfold zB qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;omega)
lemma y4 (f : Fin 6) (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    zB (qd (qW f p z t)) (qU (9*z+2*t+zs f) (qW f p z t)):=by
  fin_cases f
  · exact kS p z t hz
  · exact kT p z t hz
  · exact kR p z t hz
  · exact kL p z t hz
  · exact kP p z t hz
  · exact kV p z t hz
lemma yS {n:ℕ} {c:qE}
    (h : zB (qd c) (qU n c)) :
    qB n c = ![
      qd c 4 - qU n c 6,
      qU n c 6 - qd c 3,
      qd c 3 - qU n c 7,
      qU n c 7 - qd c 2,
      qd c 2 - qU n c 8,
      qU n c 8 - qd c 1,
      qd c 1 - qU n c 9,
      qU n c 9 - qd c 0,
      qd c 0]:=by
  obtain ⟨g9,g8,g7,g6,g5,g4,g3,g2,g1⟩:=kJ h
  have g10 : qK (qd c) (qU n c) 10=0:=rfl
  ext i
  fin_cases i <;> (
    change qK (qd c) (qU n c) (_+1) - qK (qd c) (qU n c) (_+2)=_
    simp only [Nat.reduceAdd,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,Nat.sub_zero]
    rfl)
private lemma ux (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs 0) (qW 0 p z t) =
      qW 0 ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  rw [yS (y4 0 p z t hz)]
  have hdmin:=zu 0 p z t
  have hdmax:=zt 0 p z t
  ext i
  fin_cases p <;> fin_cases i <;> (
    unfold qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;try omega)
private lemma u3 (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs 1) (qW 1 p z t) =
      qW 1 ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  rw [yS (y4 1 p z t hz)]
  have hdmin:=zu 1 p z t
  have hdmax:=zt 1 p z t
  ext i
  fin_cases p <;> fin_cases i <;> (
    unfold qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;try omega)
private lemma u1 (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs 2) (qW 2 p z t) =
      qW 2 ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  rw [yS (y4 2 p z t hz)]
  have hdmin:=zu 2 p z t
  have hdmax:=zt 2 p z t
  ext i
  fin_cases p <;> fin_cases i <;> (
    unfold qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;try omega)
private lemma u6 (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs 3) (qW 3 p z t) =
      qW 3 ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  rw [yS (y4 3 p z t hz)]
  have hdmin:=zu 3 p z t
  have hdmax:=zt 3 p z t
  ext i
  fin_cases p <;> fin_cases i <;> (
    unfold qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;try omega)
private lemma u4 (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs 4) (qW 4 p z t) =
      qW 4 ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  rw [yS (y4 4 p z t hz)]
  have hdmin:=zu 4 p z t
  have hdmax:=zt 4 p z t
  ext i
  fin_cases p <;> fin_cases i <;> (
    unfold qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;try omega)
private lemma uv (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs 5) (qW 5 p z t) =
      qW 5 ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  rw [yS (y4 5 p z t hz)]
  have hdmin:=zu 5 p z t
  have hdmax:=zt 5 p z t
  ext i
  fin_cases p <;> fin_cases i <;> (
    unfold qU qd
    rw [hdmin,hdmax]
    simp only [qA,qW,qn,zs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    dsimp;try omega)
lemma jt (f : Fin 6) (p : Fin 5) (z t : ℕ) (hz : 1 ≤ z) :
    qB (9*z+2*t+zs f) (qW f p z t) =
      qW f ⟨(p.1+1) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  fin_cases f
  · exact ux p z t hz
  · exact u3 p z t hz
  · exact u1 p z t hz
  · exact u6 p z t hz
  · exact u4 p z t hz
  · exact uv p z t hz
lemma wJ (f : Fin 6) (p : Fin 5) (z t k : ℕ) (hz : 1 ≤ z) :
    (qB (9*z+2*t+zs f))^[k] (qW f p z t) =
      qW f ⟨(p.1+k) % 5,Nat.mod_lt _ (by omega)⟩ z t:=by
  induction k generalizing p with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Nat.add_zero]
    congr 1
    ext
    dsimp
    exact (Nat.mod_eq_of_lt p.2).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply,jt f p z t hz,ih]
    congr 1
    ext
    dsimp
    rw [Nat.mod_add_mod]
    congr 1
    omega
end NS2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L1674-L5523 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164735.R1.H1.lean#L492-L843 (via LTS Wiki)
namespace NS3
open NS1
private lemma qa {a b1 b2 : ℕ} (h : b1 ≤ b2) : min a b1 ≤ min a b2 :=
  le_min (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) h)
private lemma zC {a1 a2 b1 b2 : ℕ} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) : max a1 b1 ≤ max a2 b2 :=
  max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _))
private lemma yy (A B : ℕ → ℕ)
    (h8 : B 9 ≤ B 8) (h7 : B 8 ≤ B 7) (h6 : B 7 ≤ B 6) (h5 : B 6 ≤ B 5)
    (h4 : B 5 ≤ B 4) (h3 : B 4 ≤ B 3) (h2 : B 3 ≤ B 2) (h1 : B 2 ≤ B 1) :
    qK A B 9 ≤ qK A B 8 ∧ qK A B 8 ≤ qK A B 7 ∧ qK A B 7 ≤ qK A B 6 ∧
    qK A B 6 ≤ qK A B 5 ∧ qK A B 5 ≤ qK A B 4 ∧ qK A B 4 ≤ qK A B 3 ∧
    qK A B 3 ≤ qK A B 2 ∧ qK A B 2 ≤ qK A B 1:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [qK];exact le_trans (qa h8) (le_max_left _ _)
  · simp only [qK];exact zC (qa h7) (le_trans (qa h8) (le_max_left _ _))
  · simp only [qK];exact zC (qa h6) (zC (qa h7) (le_trans (qa h8) (le_max_left _ _)))
  · simp only [qK];exact zC (qa h5) (zC (qa h6) (zC (qa h7) (le_trans (qa h8) (le_max_left _ _))))
  · simp only [qK];exact zC (qa h4) (zC (qa h5) (zC (qa h6) (zC (qa h7) (le_trans (qa h8) (le_max_left _ _)))))
  · simp only [qK];exact zC (qa h3) (zC (qa h4) (zC (qa h5) (zC (qa h6) (zC (qa h7) (le_trans (qa h8) (le_max_left _ _))))))
  · simp only [qK];exact zC (qa h2) (zC (qa h3) (zC (qa h4) (zC (qa h5) (zC (qa h6) (zC (qa h7) (le_trans (qa h8) (le_max_left _ _)))))))
  · simp only [qK];exact zC (qa h1) (zC (qa h2) (zC (qa h3) (zC (qa h4) (zC (qa h5) (zC (qa h6) (zC (qa h7) (le_trans (qa h8) (le_max_left _ _))))))))
private lemma jp {u:qE} (h : qf u=1) : 0 < u 0:=by
  unfold qf at h
  split_ifs at h <;> omega
private lemma kh (G : ℕ → ℕ) (h10 : G 10=0)
    (h9 : G 9 ≤ G 8) (h8 : G 8 ≤ G 7) (h7 : G 7 ≤ G 6) (h6 : G 6 ≤ G 5)
    (h5 : G 5 ≤ G 4) (h4 : G 4 ≤ G 3) (h3 : G 3 ≤ G 2) (h2 : G 2 ≤ G 1) :
    qA (fun i : Fin 9=>G (i.1+1) - G (i.1+2))=G 1:=by
  unfold qA
  dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two]
  change (G 1 - G 2)+(G 2 - G 3)+(G 3 - G 4)+(G 4 - G 5)+(G 5 - G 6) +
    (G 6 - G 7)+(G 7 - G 8)+(G 8 - G 9)+(G 9 - G 10)=G 1
  omega
private lemma zZ (n:ℕ) (u:qE) (i : Fin 9) (k1 k2 : ℕ)
    (hk1 : i.1+1=k1) (hk2 : i.1+2=k2) :
    qB n u i=qK (qd u) (qU n u) k1 - qK (qd u) (qU n u) k2:=by
  unfold qB
  rw [hk1,hk2]
private lemma bJ {x0 x1 x2 x3 x4 x5 x6 x7 y : ℕ}
    (h0 : x0 ≤ y) (h1 : x1 ≤ y) (h2 : x2 ≤ y) (h3 : x3 ≤ y)
    (h4 : x4 ≤ y) (h5 : x5 ≤ y) (h6 : x6 ≤ y) (h7 : x7 ≤ y) (heq : x4=y) :
    max x0 (max x1 (max x2 (max x3 (max x4 (max x5 (max x6 x7))))))=y:=by
  apply le_antisymm
  · exact max_le h0 (max_le h1 (max_le h2 (max_le h3 (max_le h4 (max_le h5 (max_le h6 h7))))))
  · rw [← heq]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
private lemma gv {x0 x1 x2 x3 x4 x5 x6 y : ℕ}
    (h0 : x0 ≤ y) (h1 : x1 ≤ y) (h2 : x2 ≤ y) (h3 : x3 ≤ y)
    (h4 : x4 ≤ y) (h5 : x5 ≤ y) (h6 : x6 ≤ y) (hge : y ≤ max x3 x4) :
    max x0 (max x1 (max x2 (max x3 (max x4 (max x5 x6)))))=y:=by
  apply le_antisymm
  · exact max_le h0 (max_le h1 (max_le h2 (max_le h3 (max_le h4 (max_le h5 h6)))))
  · refine le_trans hge (max_le ?_ ?_)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
private lemma bE {x0 x1 x2 x3 x4 x5 y : ℕ}
    (h0 : x0 ≤ y) (h1 : x1 ≤ y) (h2 : x2 ≤ y) (h3 : x3 ≤ y)
    (h4 : x4 ≤ y) (h5 : x5 ≤ y) (hge : y ≤ max x3 x4) :
    max x0 (max x1 (max x2 (max x3 (max x4 x5))))=y:=by
  apply le_antisymm
  · exact max_le h0 (max_le h1 (max_le h2 (max_le h3 (max_le h4 h5))))
  · refine le_trans hge (max_le ?_ ?_)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
private lemma bK {x0 x1 x2 x3 x4 y : ℕ}
    (h0 : x0 ≤ y) (h1 : x1 ≤ y) (h2 : x2 ≤ y) (h3 : x3 ≤ y) (h4 : x4 ≤ y) (heq : x2=y) :
    max x0 (max x1 (max x2 (max x3 x4)))=y:=by
  apply le_antisymm
  · exact max_le h0 (max_le h1 (max_le h2 (max_le h3 h4)))
  · rw [← heq]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
private lemma kr {A B : ℕ → ℕ} {s0 b g d f z : ℕ}
    (a0 : A 0=s0) (a1 : A 1=s0+b) (a2 : A 2=s0+b+g)
    (a3 : A 3=s0+b+g+d) (a4 : A 4=s0+(b+g+d+f))
    (a5 : A 5=s0+(b+g+d+f)+f) (a6 : A 6=s0+(b+g+d+f)+f+d)
    (a7 : A 7=s0+(b+g+d+f)+f+d+g)
    (b9 : B 9=s0+z) (b8 : B 8=s0+z+b) (b7 : B 7=s0+z+b+g)
    (b6 : B 6=s0+z+b+g+d) (b5 : B 5=s0+z+(b+g+d+f))
    (b4 : B 4=s0+z+(b+g+d+f)+f) (b3 : B 3=s0+z+(b+g+d+f)+f+d)
    (b2 : B 2=s0+z+(b+g+d+f)+f+d+g)
    (hlt : qK A B 2 < s0+(b+g+d+f)) :
    z < f ∧
    qK A B 9=s0 ∧
    qK A B 8=s0+min b z ∧
    qK A B 2=s0+z+b+g+d ∧
    (z < b →
      qK A B 7=s0+b ∧
      qK A B 6=s0+b+min g z ∧
      qK A B 4=s0+b+max z (g+min d z) ∧
      qK A B 3=s0+b+g+max z d ∧
      (z < g → z ≤ d → qK A B 5=s0+b+g)):=by
  have hm4 : min (A 4) (B 6) ≤ qK A B 2:=by
    simp only [qK]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  rw [a4,b6] at hm4
  have hcomb : min (s0+(b+g+d+f)) (s0+z+b+g+d) < s0+(b+g+d+f) :=
    lt_of_le_of_lt hm4 hlt
  clear hm4 hlt
  have hzf : z < f:=by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2;omega
  clear hcomb
  have g9 : qK A B 9=s0:=by
    have c0 : min (A 0) (B 9)=s0:=by rw [a0,b9];exact min_eq_left (Nat.le_add_right _ _)
    simp only [qK,c0]
  have g8 : qK A B 8=s0+min b z:=by
    have c0 : min (A 0) (B 8)=s0:=by rw [a0,b8];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9;omega)
    have c1 : min (A 1) (B 9)=s0+min b z:=by rw [a1,b9];exact Nat.add_min_add_left s0 b z
    simp only [qK,c0,c1]
    exact max_eq_right (Nat.le_add_right _ _)
  have g2 : qK A B 2=s0+z+b+g+d:=by
    have c0 : min (A 0) (B 2)=s0:=by rw [a0,b2];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8;omega)
    have c1 : min (A 1) (B 3)=s0+b:=by rw [a1,b3];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0;omega)
    have c2 : min (A 2) (B 4)=s0+b+g:=by rw [a2,b4];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1;omega)
    have c3 : min (A 3) (B 5)=s0+b+g+d:=by rw [a3,b5];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1 c2;omega)
    have c4 : min (A 4) (B 6)=s0+z+b+g+d:=by rw [a4,b6];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1 c2 c3;omega)
    have c5 : min (A 5) (B 7)=s0+z+b+g:=by rw [a5,b7];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1 c2 c3 c4;omega)
    have c6 : min (A 6) (B 8)=s0+z+b:=by rw [a6,b8];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1 c2 c3 c4 c5;omega)
    have c7 : min (A 7) (B 9)=s0+z:=by rw [a7,b9];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1 c2 c3 c4 c5 c6;omega)
    simp only [qK,c0,c1,c2,c3,c4,c5,c6,c7]
    clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g9 g8 c0 c1 c2 c3 c4 c5 c6 c7
    exact bJ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  refine ⟨hzf,g9,g8,g2,fun hzb=>?_⟩
  clear g9 g8 g2
  have g7 : qK A B 7=s0+b:=by
    have c0 : min (A 0) (B 7)=s0:=by rw [a0,b7];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2;omega)
    have c1 : min (A 1) (B 8)=s0+b:=by rw [a1,b8];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0;omega)
    have c2 : min (A 2) (B 9)=s0+z:=by rw [a2,b9];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0 c1;omega)
    simp only [qK,c0,c1,c2]
    clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0 c1 c2;omega
  have g6 : qK A B 6=s0+b+min g z:=by
    have c0 : min (A 0) (B 6)=s0:=by rw [a0,b6];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7;omega)
    have c1 : min (A 1) (B 7)=s0+b:=by rw [a1,b7];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 c0;omega)
    have c2 : min (A 2) (B 8)=s0+b+min g z:=by rw [a2,b8];clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 c0 c1;omega
    have c3 : min (A 3) (B 9)=s0+z:=by rw [a3,b9];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 c0 c1 c2;omega)
    simp only [qK,c0,c1,c2,c3]
    clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 c0 c1 c2 c3;omega
  have g4 : qK A B 4=s0+b+max z (g+min d z):=by
    have c0 : min (A 0) (B 4)=s0:=by rw [a0,b4];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6;omega)
    have c1 : min (A 1) (B 5)=s0+b:=by rw [a1,b5];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 c0;omega)
    have c2 : min (A 2) (B 6)=s0+b+g:=by rw [a2,b6];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 c0 c1;omega)
    have c3 : min (A 3) (B 7)=s0+b+g+min d z:=by rw [a3,b7];clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 c0 c1 c2;omega
    have c4 : min (A 4) (B 8)=s0+z+b:=by rw [a4,b8];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 c0 c1 c2 c3;omega)
    have c5 : min (A 5) (B 9)=s0+z:=by rw [a5,b9];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 c0 c1 c2 c3 c4;omega)
    simp only [qK,c0,c1,c2,c3,c4,c5]
    clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 c0 c1 c2 c3 c4 c5
    exact bE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g3 : qK A B 3=s0+b+g+max z d:=by
    have c0 : min (A 0) (B 3)=s0:=by rw [a0,b3];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4;omega)
    have c1 : min (A 1) (B 4)=s0+b:=by rw [a1,b4];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0;omega)
    have c2 : min (A 2) (B 5)=s0+b+g:=by rw [a2,b5];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0 c1;omega)
    have c3 : min (A 3) (B 6)=s0+b+g+d:=by rw [a3,b6];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0 c1 c2;omega)
    have c4 : min (A 4) (B 7)=s0+z+b+g:=by rw [a4,b7];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0 c1 c2 c3;omega)
    have c5 : min (A 5) (B 8)=s0+z+b:=by rw [a5,b8];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0 c1 c2 c3 c4;omega)
    have c6 : min (A 6) (B 9)=s0+z:=by rw [a6,b9];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0 c1 c2 c3 c4 c5;omega)
    simp only [qK,c0,c1,c2,c3,c4,c5,c6]
    clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 g7 g6 g4 c0 c1 c2 c3 c4 c5 c6
    exact gv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨g7,g6,g4,g3,fun hzg hzd=>?_⟩
  clear g7 g6 g4 g3
  have c0 : min (A 0) (B 5)=s0:=by rw [a0,b5];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2;omega)
  have c1 : min (A 1) (B 6)=s0+b:=by rw [a1,b6];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0;omega)
  have c2 : min (A 2) (B 7)=s0+b+g:=by rw [a2,b7];exact min_eq_left (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0 c1;omega)
  have c3 : min (A 3) (B 8)=s0+z+b:=by rw [a3,b8];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0 c1 c2;omega)
  have c4 : min (A 4) (B 9)=s0+z:=by rw [a4,b9];exact min_eq_right (by clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0 c1 c2 c3;omega)
  simp only [qK,c0,c1,c2,c3,c4]
  clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 c0 c1 c2 c3 c4
  exact bK (by omega) (by omega) (by omega) (by omega) (by omega) rfl
private lemma gk {n:ℕ} {u:qE} (hmin : qf u=1) (hmax : qV u=9)
    (hz : 1 ≤ n - 2*qA u) :
    qd u 0=u 8 ∧ qd u 1=u 8+(u 0+u 7) ∧
    qd u 2=u 8+(u 0+u 7)+(u 1+u 6) ∧
    qd u 3=u 8+(u 0+u 7)+(u 1+u 6)+(u 2+u 5) ∧
    qd u 4=u 8+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4)) ∧
    qd u 5=u 8+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4))+(u 3+u 4) ∧
    qd u 6=u 8+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4))+(u 3+u 4)+(u 2+u 5) ∧
    qd u 7=u 8+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4))+(u 3+u 4)+(u 2+u 5)+(u 1+u 6) ∧
    qd u 8=u 8+2*(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4)) ∧
    qU n u 9=u 8+(n - 2*qA u) ∧
    qU n u 8=u 8+(n - 2*qA u)+(u 0+u 7) ∧
    qU n u 7=u 8+(n - 2*qA u)+(u 0+u 7)+(u 1+u 6) ∧
    qU n u 6=u 8+(n - 2*qA u)+(u 0+u 7)+(u 1+u 6)+(u 2+u 5) ∧
    qU n u 5=u 8+(n - 2*qA u)+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4)) ∧
    qU n u 4=u 8+(n - 2*qA u)+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4))+(u 3+u 4) ∧
    qU n u 3=u 8+(n - 2*qA u)+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4))+(u 3+u 4)+(u 2+u 5) ∧
    qU n u 2=u 8+(n - 2*qA u)+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4))+(u 3+u 4)+(u 2+u 5)+(u 1+u 6) ∧
    qU n u 1=u 8+(n - 2*qA u)+2*(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4)):=by
  have hvs : qA u=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8:=rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (
    simp only [qU,Nat.reduceSub,qd,hmin,hmax,Nat.reduceEqDiff,↓reduceIte]
    omega)
private lemma kY {G : ℕ → ℕ} {s0 b g d f z : ℕ}
    (g10 : G 10=0) (g9 : G 9=s0) (g8 : G 8=s0+min b z)
    (g2 : G 2=s0+z+b+g+d) (g1 : G 1=s0+(b+g+d+f))
    (le5 : G 6 ≤ G 5) (le4 : G 5 ≤ G 4)
    (hz : 1 ≤ z) (hzf : z < f)
    (hrest : z < b → G 7=s0+b ∧ G 6=s0+b+min g z ∧
      G 4=s0+b+max z (g+min d z) ∧ G 3=s0+b+g+max z d ∧
      (z < g → z ≤ d → G 5=s0+b+g)) :
    G 9 - G 10=s0 ∧ G 1 - G 2=f - z ∧ G 8 - G 9=min b z ∧
    (z < b →
      (G 4 - G 5)+(G 5 - G 6)=max z (g+min d z) - min g z ∧
      (z < g →
        z ≤ (G 3 - G 4)+(G 6 - G 7) ∧
        (z ≤ d →
          G 2 - G 3=z ∧ G 3 - G 4=d - z ∧ G 4 - G 5=z ∧
          G 5 - G 6=g - z ∧ G 6 - G 7=z ∧ G 7 - G 8=b - z ∧ G 8 - G 9=z))):=by
  have e8 : G 9 - G 10=s0:=by rw [g9,g10];omega
  have e0 : G 1 - G 2=f - z:=by rw [g1,g2];clear hrest;omega
  have e7 : G 8 - G 9=min b z:=by rw [g8,g9];clear hrest;omega
  refine ⟨e8,e0,e7,fun hzb=>?_⟩
  obtain ⟨g7,g6,g4,g3,hex⟩:=hrest hzb
  clear hrest
  have e34 : (G 4 - G 5)+(G 5 - G 6)=max z (g+min d z) - min g z:=by
    have h46 : (G 4 - G 5)+(G 5 - G 6)=G 4 - G 6:=by clear hex g7 g6 g4 g3 g2 g1 g8 g9 g10 e8 e0 e7;omega
    rw [h46,g4,g6];clear hex g7 g6 g4 g3 g2 g1 g8 g9 g10 e8 e0 e7 h46 le5 le4;omega
  refine ⟨e34,fun hzg=>?_⟩
  have e25 : z ≤ (G 3 - G 4)+(G 6 - G 7):=by
    rw [g3,g4,g6,g7];clear hex g7 g6 g4 g3 g2 g1 g8 g9 g10 e8 e0 e7 e34 le5 le4;omega
  refine ⟨e25,fun hzd=>?_⟩
  have g5:=hex hzg hzd
  clear hex e34 e25 le5 le4
  have d1 : G 2 - G 3=z:=by rw [g2,g3];clear g7 g6 g4 g5 g1 g8 g9 g10 e8 e0 e7;omega
  have d2 : G 3 - G 4=d - z:=by rw [g3,g4];clear g7 g6 g2 g5 g1 g8 g9 g10 e8 e0 e7 d1;omega
  have d3 : G 4 - G 5=z:=by rw [g4,g5];clear g7 g6 g2 g3 g1 g8 g9 g10 e8 e0 e7 d1 d2;omega
  have d4 : G 5 - G 6=g - z:=by rw [g5,g6];clear g7 g4 g2 g3 g1 g8 g9 g10 e8 e0 e7 d1 d2 d3;omega
  have d5 : G 6 - G 7=z:=by rw [g6,g7];clear g5 g4 g2 g3 g1 g8 g9 g10 e8 e0 e7 d1 d2 d3 d4;omega
  have d6 : G 7 - G 8=b - z:=by rw [g7,g8];clear g5 g6 g4 g2 g3 g1 g9 g10 e8 e0 e7 d1 d2 d3 d4 d5;omega
  have d7 : G 8 - G 9=z:=by rw [e7];clear g5 g6 g7 g4 g2 g3 g8 g9 g10 g1 e8 e0 e7 d1 d2 d3 d4 d5 d6;omega
  exact ⟨d1,d2,d3,d4,d5,d6,d7⟩
private lemma uY (u:qE) :
    qA u=u 8+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4)):=by
  unfold qA
  generalize u 0=x0;generalize u 1=x1;generalize u 2=x2
  generalize u 3=x3;generalize u 4=x4;generalize u 5=x5
  generalize u 6=x6;generalize u 7=x7;generalize u 8=x8
  omega
private lemma kZ {a b : ℕ} (h : 0 < a - b) : b < a:=by omega
private lemma wB {n z : ℕ} {u v : qE} (hv : qB n u=v)
    (hu_min : qf u=1) (hu_max : qV u=9) (hv_min : qf v=1)
    (hz_eq : z=n - 2*qA u) (hz : 1 ≤ z) (hsum : qA v=qA u) :
    v 8=u 8 ∧ z < u 3+u 4 ∧
    v 0+v 7=(u 3+u 4 - z)+min (u 0+u 7) z ∧
    (z < u 0+u 7 →
      v 3+v 4=max z (u 1+u 6+min (u 2+u 5) z) - min (u 1+u 6) z ∧
      (z < u 1+u 6 →
        z ≤ v 2+v 5 ∧
        (z ≤ u 2+u 5 →
          v 2+v 5=u 2+u 5 ∧
          v 0=u 3+u 4 - z ∧ v 1=z ∧ v 2=u 2+u 5 - z ∧ v 3=z ∧
          v 4=u 1+u 6 - z ∧ v 5=z ∧ v 6=u 0+u 7 - z ∧ v 7=z))):=by
  have hz' : 1 ≤ n - 2*qA u:=by rw [← hz_eq];exact hz
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,_,b9,b8,b7,b6,b5,b4,b3,b2,b1⟩ :=
    gk hu_min hu_max hz'
  have hb89 : qU n u 9 ≤ qU n u 8:=by rw [b9,b8];exact Nat.le_add_right _ _
  have hb78 : qU n u 8 ≤ qU n u 7:=by rw [b8,b7];exact Nat.le_add_right _ _
  have hb67 : qU n u 7 ≤ qU n u 6:=by rw [b7,b6];exact Nat.le_add_right _ _
  have hb56 : qU n u 6 ≤ qU n u 5:=by
    rw [b6,b5];simp only [← add_assoc];exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hb45 : qU n u 5 ≤ qU n u 4:=by rw [b5,b4];exact Nat.le_add_right _ _
  have hb34 : qU n u 4 ≤ qU n u 3:=by rw [b4,b3];exact Nat.le_add_right _ _
  have hb23 : qU n u 3 ≤ qU n u 2:=by rw [b3,b2];exact Nat.le_add_right _ _
  have hb12 : qU n u 2 ≤ qU n u 1:=by
    rw [b2,b1]
    generalize u 0+u 7=x1;generalize u 1+u 6=x2
    generalize u 2+u 5=x3;generalize u 3+u 4=x4
    generalize u 8=x0;generalize n - 2*qA u=zz
    clear a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 b1 hb89 hb78 hb67 hb56 hb45 hb34 hb23
      hv hu_min hu_max hv_min hz_eq hz hz' hsum
    omega
  obtain ⟨le8,le7,le6,le5,le4,le3,le2,le1⟩ :=
    yy (qd u) (qU n u) hb89 hb78 hb67 hb56 hb45 hb34 hb23 hb12
  have g10_raw : qK (qd u) (qU n u) 10=0:=rfl
  have htele : qA v=qK (qd u) (qU n u) 1:=by
    rw [← hv]
    exact kh (qK (qd u) (qU n u)) g10_raw le8 le7 le6 le5 le4 le3 le2 le1
  have hG1_raw : qK (qd u) (qU n u) 1=u 8+(u 0+u 7+(u 1+u 6)+(u 2+u 5)+(u 3+u 4)):=by
    rw [← htele,hsum,uY u]
  have hv0_pos_raw : 0 < qK (qd u) (qU n u) 1 - qK (qd u) (qU n u) 2:=by
    rw [← zZ n u 0 1 2 rfl rfl,hv]
    exact jp hv_min
  rw [hG1_raw] at hv0_pos_raw
  have hlt_raw:=kZ hv0_pos_raw
  obtain ⟨hzf_raw,g9_raw,g8_raw,g2_raw,hrest_raw⟩ :=
    kr a0 a1 a2 a3 a4 a5 a6 a7 b9 b8 b7 b6 b5 b4 b3 b2 hlt_raw
  rw [← hz_eq] at hzf_raw g8_raw g2_raw hrest_raw
  obtain ⟨e8,e0,e7,erest⟩ :=
    kY g10_raw g9_raw g8_raw g2_raw hG1_raw le5 le4 hz hzf_raw hrest_raw
  have v0_eq : v 0=qK (qd u) (qU n u) 1 - qK (qd u) (qU n u) 2:=by rw [← hv];exact zZ n u 0 1 2 rfl rfl
  have v1_eq : v 1=qK (qd u) (qU n u) 2 - qK (qd u) (qU n u) 3:=by rw [← hv];exact zZ n u 1 2 3 rfl rfl
  have v2_eq : v 2=qK (qd u) (qU n u) 3 - qK (qd u) (qU n u) 4:=by rw [← hv];exact zZ n u 2 3 4 rfl rfl
  have v3_eq : v 3=qK (qd u) (qU n u) 4 - qK (qd u) (qU n u) 5:=by rw [← hv];exact zZ n u 3 4 5 rfl rfl
  have v4_eq : v 4=qK (qd u) (qU n u) 5 - qK (qd u) (qU n u) 6:=by rw [← hv];exact zZ n u 4 5 6 rfl rfl
  have v5_eq : v 5=qK (qd u) (qU n u) 6 - qK (qd u) (qU n u) 7:=by rw [← hv];exact zZ n u 5 6 7 rfl rfl
  have v6_eq : v 6=qK (qd u) (qU n u) 7 - qK (qd u) (qU n u) 8:=by rw [← hv];exact zZ n u 6 7 8 rfl rfl
  have v7_eq : v 7=qK (qd u) (qU n u) 8 - qK (qd u) (qU n u) 9:=by rw [← hv];exact zZ n u 7 8 9 rfl rfl
  have v8_eq : v 8=qK (qd u) (qU n u) 9 - qK (qd u) (qU n u) 10:=by rw [← hv];exact zZ n u 8 9 10 rfl rfl
  refine ⟨v8_eq.trans e8,hzf_raw,by rw [v0_eq,v7_eq,e0,e7],fun hzb=>?_⟩
  obtain ⟨e34,eg⟩:=erest hzb
  refine ⟨by rw [v3_eq,v4_eq];exact e34,fun hzg=>?_⟩
  obtain ⟨e25,ed⟩:=eg hzg
  refine ⟨by rw [v2_eq,v5_eq];exact e25,fun hzd=>?_⟩
  obtain ⟨d1,d2,d3,d4,d5,d6,d7⟩:=ed hzd
  have hv2 : v 2=u 2+u 5 - z:=v2_eq.trans d2
  have hv5 : v 5=z:=v5_eq.trans d5
  have hv25 : v 2+v 5=u 2+u 5:=by rw [hv2,hv5];exact Nat.sub_add_cancel hzd
  exact ⟨hv25,v0_eq.trans e0,v1_eq.trans d1,hv2,v3_eq.trans d3,
    v4_eq.trans d4,hv5,v6_eq.trans d6,v7_eq.trans d7⟩
private lemma kb {z b0 b1 b2 b3 b4 f0 f1 f2 f3 f4 : ℕ}
    (hf0 : z < f0) (hf1 : z < f1) (hf2 : z < f2) (hf3 : z < f3) (hf4 : z < f4)
    (hb1 : b1=(f0 - z)+min b0 z)
    (hb2 : b2=(f1 - z)+min b1 z)
    (hb3 : b3=(f2 - z)+min b2 z)
    (hb4 : b4=(f3 - z)+min b3 z)
    (hb0 : b0=(f4 - z)+min b4 z) :
    z < b0 ∧ z < b1 ∧ z < b2 ∧ z < b3 ∧ z < b4:=by
  have s1 : min b0 z+1 ≤ b1:=by omega
  have s2 : min b1 z+1 ≤ b2:=by omega
  have s3 : min b2 z+1 ≤ b3:=by omega
  have s4 : min b3 z+1 ≤ b4:=by omega
  have s0 : min b4 z+1 ≤ b0:=by omega
  clear hb0 hb1 hb2 hb3 hb4 hf0 hf1 hf2 hf3 hf4
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩
private lemma yd {z g d f_next : ℕ} (hzf : z < f_next)
    (heq : f_next=max z (g+min d z) - min g z) : z < g:=by
  omega
lemma jA (n:ℕ) (c:qE)
    (hcyc : qk n c)
    (hz : 1 ≤ n - 2*qA c)
    (hsum : ∀ t < 5,qA ((qB n)^[t] c)=qA c)
    (hpair : ∀ t < 5,qf ((qB n)^[t] c)=1 ∧ qV ((qB n)^[t] c)=9) : False:=by
  generalize hc0 : c=c0
  generalize hc1 : qB n c0=c1
  generalize hc2 : qB n c1=c2
  generalize hc3 : qB n c2=c3
  generalize hc4 : qB n c3=c4
  have hit1 : (qB n)^[1] c=c1:=by rw [Function.iterate_one,hc0,hc1]
  have hit2 : (qB n)^[2] c=c2:=by rw [Function.iterate_succ_apply',hit1,hc2]
  have hit3 : (qB n)^[3] c=c3:=by rw [Function.iterate_succ_apply',hit2,hc3]
  have hit4 : (qB n)^[4] c=c4:=by rw [Function.iterate_succ_apply',hit3,hc4]
  have hc5 : qB n c4=c0:=by
    have h5:=hcyc.2.1
    rw [Function.iterate_succ_apply',hit4,hc0] at h5
    exact h5
  have hne : c1 ≠ c0:=by rw [← hc1,← hc0];exact hcyc.2.2
  have hs0 : qA c0=qA c:=by rw [hc0]
  have hs1 : qA c1=qA c:=by rw [← hit1];exact hsum 1 (by decide)
  have hs2 : qA c2=qA c:=by rw [← hit2];exact hsum 2 (by decide)
  have hs3 : qA c3=qA c:=by rw [← hit3];exact hsum 3 (by decide)
  have hs4 : qA c4=qA c:=by rw [← hit4];exact hsum 4 (by decide)
  obtain ⟨m0,x0⟩:=hpair 0 (by decide);rw [Function.iterate_zero_apply,hc0] at m0 x0
  obtain ⟨m1,x1⟩:=hpair 1 (by decide);rw [hit1] at m1 x1
  obtain ⟨m2,x2⟩:=hpair 2 (by decide);rw [hit2] at m2 x2
  obtain ⟨m3,x3⟩:=hpair 3 (by decide);rw [hit3] at m3 x3
  obtain ⟨m4,x4⟩:=hpair 4 (by decide);rw [hit4] at m4 x4
  generalize hz_def : n - 2*qA c=z at hz
  obtain ⟨e8_0,hf0,hb_step0,r0⟩:=wB hc1 m0 x0 m1 (by rw [hs0,hz_def]) hz (by rw [hs1,hs0])
  obtain ⟨_,hf1,hb_step1,r1⟩:=wB hc2 m1 x1 m2 (by rw [hs1,hz_def]) hz (by rw [hs2,hs1])
  obtain ⟨_,hf2,hb_step2,r2⟩:=wB hc3 m2 x2 m3 (by rw [hs2,hz_def]) hz (by rw [hs3,hs2])
  obtain ⟨_,hf3,hb_step3,r3⟩:=wB hc4 m3 x3 m4 (by rw [hs3,hz_def]) hz (by rw [hs4,hs3])
  obtain ⟨_,hf4,hb_step4,r4⟩:=wB hc5 m4 x4 m0 (by rw [hs4,hz_def]) hz (by rw [hs0,hs4])
  obtain ⟨hb0,hb1,hb2,hb3,hb4⟩ :=
    kb hf0 hf1 hf2 hf3 hf4 hb_step0 hb_step1 hb_step2 hb_step3 hb_step4
  obtain ⟨hf_eq0,rg0⟩:=r0 hb0
  obtain ⟨hf_eq1,rg1⟩:=r1 hb1
  obtain ⟨hf_eq2,rg2⟩:=r2 hb2
  obtain ⟨hf_eq3,rg3⟩:=r3 hb3
  obtain ⟨hf_eq4,rg4⟩:=r4 hb4
  have hg0 : z < c0 1+c0 6:=yd hf1 hf_eq0
  have hg1 : z < c1 1+c1 6:=yd hf2 hf_eq1
  have hg2 : z < c2 1+c2 6:=yd hf3 hf_eq2
  have hg3 : z < c3 1+c3 6:=yd hf4 hf_eq3
  have hg4 : z < c4 1+c4 6:=yd hf0 hf_eq4
  obtain ⟨hd1,ex0⟩:=rg0 hg0
  obtain ⟨hd2,ex1⟩:=rg1 hg1
  obtain ⟨hd3,ex2⟩:=rg2 hg2
  obtain ⟨hd4,ex3⟩:=rg3 hg3
  obtain ⟨hd0,ex4⟩:=rg4 hg4
  obtain ⟨_,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩:=ex0 hd0
  obtain ⟨_,v2_0,v2_1,_,v2_3,v2_4,_,v2_6,v2_7⟩:=ex1 hd1
  obtain ⟨_,v3_0,v3_1,_,v3_3,v3_4,_,v3_6,v3_7⟩:=ex2 hd2
  obtain ⟨_,v4_0,v4_1,_,v4_3,v4_4,_,v4_6,v4_7⟩:=ex3 hd3
  obtain ⟨hd_eq4,v0_0,v0_1,v0_2,v0_3,v0_4,v0_5,v0_6,v0_7⟩:=ex4 hd4
  have b1_eq : c1 0+c1 7=c0 3+c0 4:=by rw [v1_0,v1_7];exact Nat.sub_add_cancel (le_of_lt hf0)
  have g1_eq : c1 1+c1 6=c0 0+c0 7:=by rw [v1_1,v1_6,add_comm];exact Nat.sub_add_cancel (le_of_lt hb0)
  have f1_eq : c1 3+c1 4=c0 1+c0 6:=by rw [v1_3,v1_4,add_comm];exact Nat.sub_add_cancel (le_of_lt hg0)
  have b2_eq : c2 0+c2 7=c1 3+c1 4:=by rw [v2_0,v2_7];exact Nat.sub_add_cancel (le_of_lt hf1)
  have g2_eq : c2 1+c2 6=c1 0+c1 7:=by rw [v2_1,v2_6,add_comm];exact Nat.sub_add_cancel (le_of_lt hb1)
  have f2_eq : c2 3+c2 4=c1 1+c1 6:=by rw [v2_3,v2_4,add_comm];exact Nat.sub_add_cancel (le_of_lt hg1)
  have b3_eq : c3 0+c3 7=c2 3+c2 4:=by rw [v3_0,v3_7];exact Nat.sub_add_cancel (le_of_lt hf2)
  have g3_eq : c3 1+c3 6=c2 0+c2 7:=by rw [v3_1,v3_6,add_comm];exact Nat.sub_add_cancel (le_of_lt hb2)
  have f3_eq : c3 3+c3 4=c2 1+c2 6:=by rw [v3_3,v3_4,add_comm];exact Nat.sub_add_cancel (le_of_lt hg2)
  have b4_eq : c4 0+c4 7=c3 3+c3 4:=by rw [v4_0,v4_7];exact Nat.sub_add_cancel (le_of_lt hf3)
  have g4_eq : c4 1+c4 6=c3 0+c3 7:=by rw [v4_1,v4_6,add_comm];exact Nat.sub_add_cancel (le_of_lt hb3)
  have f4_eq : c4 3+c4 4=c3 1+c3 6:=by rw [v4_3,v4_4,add_comm];exact Nat.sub_add_cancel (le_of_lt hg3)
  have b0_eq : c0 0+c0 7=c4 3+c4 4:=by rw [v0_0,v0_7];exact Nat.sub_add_cancel (le_of_lt hf4)
  have g0_eq : c0 1+c0 6=c4 0+c4 7:=by rw [v0_1,v0_6,add_comm];exact Nat.sub_add_cancel (le_of_lt hb4)
  have f0_eq : c0 3+c0 4=c4 1+c4 6:=by rw [v0_3,v0_4,add_comm];exact Nat.sub_add_cancel (le_of_lt hg4)
  have eq_f0_f4 : c0 3+c0 4=c4 3+c4 4:=by
    rw [f0_eq,g4_eq,b3_eq,f2_eq,g1_eq,b0_eq]
  have eq_g0_g4 : c0 1+c0 6=c4 1+c4 6:=by
    rw [g0_eq,b4_eq,f3_eq,g2_eq,b1_eq,f0_eq]
  have eq_b0_b4 : c0 0+c0 7=c4 0+c4 7:=by
    rw [b0_eq,f4_eq,g3_eq,b2_eq,f1_eq,g0_eq]
  have eq0 : c1 0=c0 0:=by rw [v1_0,v0_0,eq_f0_f4]
  have eq1 : c1 1=c0 1:=by rw [v1_1,v0_1]
  have eq2 : c1 2=c0 2:=by rw [v1_2,hd_eq4,← v0_2]
  have eq3 : c1 3=c0 3:=by rw [v1_3,v0_3]
  have eq4 : c1 4=c0 4:=by rw [v1_4,v0_4,eq_g0_g4]
  have eq5 : c1 5=c0 5:=by rw [v1_5,v0_5]
  have eq6 : c1 6=c0 6:=by rw [v1_6,v0_6,eq_b0_b4]
  have eq7 : c1 7=c0 7:=by rw [v1_7,v0_7]
  have eq8 : c1 8=c0 8:=e8_0
  apply hne
  ext i
  fin_cases i <;> assumption
end NS3
namespace NS4
open NS1
def qn : Fin 6 → Fin 5 → qE
  | 0,0=>![0,1,1,1,0,0,0,2,0]
  | 0,1=>![0,1,0,1,0,1,1,1,0]
  | 0,2=>![0,1,0,1,1,1,0,1,0]
  | 0,3=>![1,1,0,1,0,1,0,1,0]
  | 0,4=>![0,1,0,1,0,2,0,0,1]
  | 1,0=>![0,1,1,1,1,0,0,2,0]
  | 1,1=>![1,1,0,1,0,1,1,1,0]
  | 1,2=>![0,1,0,1,1,2,0,0,1]
  | 1,3=>![1,1,1,1,0,0,0,2,0]
  | 1,4=>![0,1,0,1,0,2,1,0,1]
  | 2,0=>![0,1,1,1,0,0,1,2,0]
  | 2,1=>![0,1,0,1,1,1,1,1,0]
  | 2,2=>![1,1,0,1,1,1,0,1,0]
  | 2,3=>![1,1,0,1,0,2,0,0,1]
  | 2,4=>![0,1,1,1,0,1,0,1,1]
  | 3,0=>![1,1,1,1,0,0,1,2,0]
  | 3,1=>![0,1,0,1,1,2,1,0,1]
  | 3,2=>![1,1,1,1,1,0,0,2,0]
  | 3,3=>![1,1,0,1,0,2,1,0,1]
  | 3,4=>![0,1,1,1,1,1,0,1,1]
  | 4,0=>![0,1,1,1,1,0,1,2,0]
  | 4,1=>![1,1,0,1,1,1,1,1,0]
  | 4,2=>![1,1,0,1,1,2,0,0,1]
  | 4,3=>![1,1,1,1,0,1,0,1,1]
  | 4,4=>![0,1,1,1,0,1,1,1,1]
  | 5,0=>![1,1,1,1,1,0,1,2,0]
  | 5,1=>![1,1,0,1,1,2,1,0,1]
  | 5,2=>![1,1,1,1,1,1,0,1,1]
  | 5,3=>![1,1,1,1,0,1,1,1,1]
  | 5,4=>![0,1,1,1,1,1,1,1,1]
def qW (f : Fin 6) (p : Fin 5) (z t : ℕ) : qE :=
  fun i=>qn f p i +
    (if i.1=1 ∨ i.1=3 ∨ i.1=5 ∨ i.1=7 then z - 1 else 0) +
    (if i.1=2 then t else 0)
private def wp (c0 c1 c2 c3 c4 c5 c6 c7 _c8 : ℕ) : ℕ :=
  if 0 < c0 then 1 else if 0 < c1 then 2 else if 0 < c2 then 3
  else if 0 < c3 then 4 else if 0 < c4 then 5 else if 0 < c5 then 6
  else if 0 < c6 then 7 else if 0 < c7 then 8 else 9
private def wm (_c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : ℕ :=
  if 0 < c8 then 9 else if 0 < c7 then 8 else if 0 < c6 then 7
  else if 0 < c5 then 6 else if 0 < c4 then 5 else if 0 < c3 then 4
  else if 0 < c2 then 3 else if 0 < c1 then 2 else 1
private def yR (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : ℕ → ℕ
  | 0=>c0 | 1=>c1 | 2=>c2 | 3=>c3 | 4=>c4
  | 5=>c5 | 6=>c6 | 7=>c7 | 8=>c8 | _=>0
private def yZ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : ℕ → ℕ
  | 0=>c8
  | 1=>c8+c0+c7
  | 2=>c8+c0+c7+c1+c6
  | 3=>c8+c0+c7+c1+c6+c2+c5
  | 4=>c0+c1+c2+c3+c4+c5+c6+c7+c8
  | 5=>c0+c1+c2+c3+c4+c5+c6+c7+c8+c3+c4
  | 6=>c0+c1+c2+c3+c4+c5+c6+c7+c8+c3+c4+c2+c5
  | 7=>c0+c1+c2+c3+c4+c5+c6+c7+c8+c3+c4+c2+c5+c1+c6
  | 8=>c0+c1+c2+c3+c4+c5+c6+c7+c8+c3+c4+c2+c5+c1+c6+c0+c7
  | _=>0
private def zH (dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a : ℕ) : ℕ :=
  yZ c0 c1 c2 c3 c4 c5 c6 c7 c8 a+(if dm=a+1 then 1 else 0) - (if dx=9 - a then 1 else 0)
private lemma yx (c:qE) {a:ℕ} (ha : a ≤ 8) :
    qd c a=zH (qf c) (qV c) (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) a:=by
  interval_cases a <;> rfl
private lemma ue (c:qE) {d:ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    yR (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (d - 1)=c ⟨d - 1,by omega⟩:=by
  interval_cases d <;> rfl
private lemma k8 {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (h1 : 1 ≤ c0+c1+c2+c3+c4+c5+c6+c7+c8) :
    1 ≤ wp c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧
    wp c0 c1 c2 c3 c4 c5 c6 c7 c8 ≤ 9 ∧
    (∀ d,1 ≤ d → d ≤ 9 → d < wp c0 c1 c2 c3 c4 c5 c6 c7 c8 →
      yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (d - 1)=0) ∧
    1 ≤ yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (wp c0 c1 c2 c3 c4 c5 c6 c7 c8 - 1):=by
  by_cases h0 : 0 < c0
  · simp only [wp,h0,↓reduceIte,Nat.reduceSub]
    exact ⟨by omega,by omega,fun d hd1 _ h=>by omega,by simp only [yR];omega⟩
  · by_cases h1' : 0 < c1
    · simp only [wp,h0,h1',↓reduceIte,Nat.reduceSub]
      exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d;simp only [Nat.reduceSub,yR];omega,by simp only [yR];omega⟩
    · by_cases h2 : 0 < c2
      · simp only [wp,h0,h1',h2,↓reduceIte,Nat.reduceSub]
        exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
      · by_cases h3 : 0 < c3
        · simp only [wp,h0,h1',h2,h3,↓reduceIte,Nat.reduceSub]
          exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
        · by_cases h4 : 0 < c4
          · simp only [wp,h0,h1',h2,h3,h4,↓reduceIte,Nat.reduceSub]
            exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
          · by_cases h5 : 0 < c5
            · simp only [wp,h0,h1',h2,h3,h4,h5,↓reduceIte,Nat.reduceSub]
              exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
            · by_cases h6 : 0 < c6
              · simp only [wp,h0,h1',h2,h3,h4,h5,h6,↓reduceIte,Nat.reduceSub]
                exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
              · by_cases h7 : 0 < c7
                · simp only [wp,h0,h1',h2,h3,h4,h5,h6,h7,↓reduceIte,Nat.reduceSub]
                  exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
                · simp only [wp,h0,h1',h2,h3,h4,h5,h6,h7,↓reduceIte,Nat.reduceSub]
                  exact ⟨by omega,by omega,fun d hd1 _ h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
private lemma k6 {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (h1 : 1 ≤ c0+c1+c2+c3+c4+c5+c6+c7+c8) :
    1 ≤ wm c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧
    wm c0 c1 c2 c3 c4 c5 c6 c7 c8 ≤ 9 ∧
    (∀ d,1 ≤ d → d ≤ 9 → wm c0 c1 c2 c3 c4 c5 c6 c7 c8 < d →
      yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (d - 1)=0) ∧
    1 ≤ yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (wm c0 c1 c2 c3 c4 c5 c6 c7 c8 - 1):=by
  by_cases h8 : 0 < c8
  · simp only [wm,h8,↓reduceIte,Nat.reduceSub]
    exact ⟨by omega,by omega,fun d _ hd9 h=>by omega,by simp only [yR];omega⟩
  · by_cases h7 : 0 < c7
    · simp only [wm,h8,h7,↓reduceIte,Nat.reduceSub]
      exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d;simp only [Nat.reduceSub,yR];omega,by simp only [yR];omega⟩
    · by_cases h6 : 0 < c6
      · simp only [wm,h8,h7,h6,↓reduceIte,Nat.reduceSub]
        exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
      · by_cases h5 : 0 < c5
        · simp only [wm,h8,h7,h6,h5,↓reduceIte,Nat.reduceSub]
          exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
        · by_cases h4 : 0 < c4
          · simp only [wm,h8,h7,h6,h5,h4,↓reduceIte,Nat.reduceSub]
            exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
          · by_cases h3 : 0 < c3
            · simp only [wm,h8,h7,h6,h5,h4,h3,↓reduceIte,Nat.reduceSub]
              exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
            · by_cases h2 : 0 < c2
              · simp only [wm,h8,h7,h6,h5,h4,h3,h2,↓reduceIte,Nat.reduceSub]
                exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
              · by_cases h1' : 0 < c1
                · simp only [wm,h8,h7,h6,h5,h4,h3,h2,h1',↓reduceIte,Nat.reduceSub]
                  exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
                · simp only [wm,h8,h7,h6,h5,h4,h3,h2,h1',↓reduceIte,Nat.reduceSub]
                  exact ⟨by omega,by omega,fun d _ hd9 h=>by interval_cases d <;> (simp only [Nat.reduceSub,yR];omega),by simp only [yR];omega⟩
private lemma ur {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (h1 : 1 ≤ c0+c1+c2+c3+c4+c5+c6+c7+c8) :
    let dm:=wp c0 c1 c2 c3 c4 c5 c6 c7 c8
    let dx:=wm c0 c1 c2 c3 c4 c5 c6 c7 c8
    1 ≤ dm ∧ dm ≤ dx ∧ dx ≤ 9 ∧
    (∀ d,1 ≤ d → d ≤ 9 → (d < dm ∨ dx < d) → yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (d - 1)=0) ∧
    1 ≤ yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (dm - 1) ∧
    1 ≤ yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (dx - 1):=by
  obtain ⟨hdm1,hdm9,hzm,hpm⟩:=k8 h1
  obtain ⟨hdx1,hdx9,hzx,hpx⟩:=k6 h1
  have hdmdx : wp c0 c1 c2 c3 c4 c5 c6 c7 c8 ≤ wm c0 c1 c2 c3 c4 c5 c6 c7 c8:=by
    by_cases hle : wp c0 c1 c2 c3 c4 c5 c6 c7 c8 ≤ wm c0 c1 c2 c3 c4 c5 c6 c7 c8
    · exact hle
    · have hz:=hzm _ hdx1 hdx9 (by omega)
      omega
  refine ⟨hdm1,hdmdx,hdx9,?_,hpm,hpx⟩
  intro d hd1 hd9 h
  rcases h with hm | hx
  · exact hzm d hd1 hd9 hm
  · exact hzx d hd1 hd9 hx
private lemma uz {n dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (h1 : 1 ≤ c0+c1+c2+c3+c4+c5+c6+c7+c8)
    (h2n : 2*(c0+c1+c2+c3+c4+c5+c6+c7+c8) ≤ n)
    (hdm1 : 1 ≤ dm) (hdmdx : dm ≤ dx) (hdx9 : dx ≤ 9)
    (hzero : ∀ d,1 ≤ d → d ≤ 9 → (d < dm ∨ dx < d) → yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (d - 1)=0)
    (hpdm : 1 ≤ yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (dm - 1))
    (hpdx : 1 ≤ yR c0 c1 c2 c3 c4 c5 c6 c7 c8 (dx - 1)) :
    (∀ a ≤ 8,(zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a : ℤ) =
      (yZ c0 c1 c2 c3 c4 c5 c6 c7 c8 a : ℤ)+(if dm=a+1 then 1 else 0) - (if dx=9 - a then 1 else 0)) ∧
    (∀ a ≤ 8,zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a ≤ n) ∧
    (∀ a < 8,zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a ≤ zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (a+1)) ∧
    (∀ a,a < dm - 1 → a < 9 - dx → zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a=0) ∧
    1 ≤ zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (dm - 1) ∧
    (2 ≤ dx → 1 ≤ zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (10 - dx)):=by
  have z1 : 1 < dm ∨ dx < 1 → c0=0:=hzero 1 (by omega) (by omega)
  have z2 : 2 < dm ∨ dx < 2 → c1=0:=hzero 2 (by omega) (by omega)
  have z3 : 3 < dm ∨ dx < 3 → c2=0:=hzero 3 (by omega) (by omega)
  have z4 : 4 < dm ∨ dx < 4 → c3=0:=hzero 4 (by omega) (by omega)
  have z5 : 5 < dm ∨ dx < 5 → c4=0:=hzero 5 (by omega) (by omega)
  have z6 : 6 < dm ∨ dx < 6 → c5=0:=hzero 6 (by omega) (by omega)
  have z7 : 7 < dm ∨ dx < 7 → c6=0:=hzero 7 (by omega) (by omega)
  have z8 : 8 < dm ∨ dx < 8 → c7=0:=hzero 8 (by omega) (by omega)
  have z9 : 9 < dm ∨ dx < 9 → c8=0:=hzero 9 (by omega) (by omega)
  have p1 : dm=1 → 1 ≤ c0:=fun e=>by subst e;exact hpdm
  have p2 : dm=2 → 1 ≤ c1:=fun e=>by subst e;exact hpdm
  have p3 : dm=3 → 1 ≤ c2:=fun e=>by subst e;exact hpdm
  have p4 : dm=4 → 1 ≤ c3:=fun e=>by subst e;exact hpdm
  have p5 : dm=5 → 1 ≤ c4:=fun e=>by subst e;exact hpdm
  have p6 : dm=6 → 1 ≤ c5:=fun e=>by subst e;exact hpdm
  have p7 : dm=7 → 1 ≤ c6:=fun e=>by subst e;exact hpdm
  have p8 : dm=8 → 1 ≤ c7:=fun e=>by subst e;exact hpdm
  have q1 : dx=1 → 1 ≤ c0:=fun e=>by subst e;exact hpdx
  have q2 : dx=2 → 1 ≤ c1:=fun e=>by subst e;exact hpdx
  have q3 : dx=3 → 1 ≤ c2:=fun e=>by subst e;exact hpdx
  have q4 : dx=4 → 1 ≤ c3:=fun e=>by subst e;exact hpdx
  have q5 : dx=5 → 1 ≤ c4:=fun e=>by subst e;exact hpdx
  have q6 : dx=6 → 1 ≤ c5:=fun e=>by subst e;exact hpdx
  have q7 : dx=7 → 1 ≤ c6:=fun e=>by subst e;exact hpdx
  have q8 : dx=8 → 1 ≤ c7:=fun e=>by subst e;exact hpdx
  have q9 : dx=9 → 1 ≤ c8:=fun e=>by subst e;exact hpdx
  have hdm9 : dm ≤ 9:=by omega
  clear hzero hpdm hpdx
  have hint : ∀ a ≤ 8,(zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a : ℤ) =
      (yZ c0 c1 c2 c3 c4 c5 c6 c7 c8 a : ℤ)+(if dm=a+1 then 1 else 0) - (if dx=9 - a then 1 else 0):=by
    clear z1 z2 z3 z4 z5 z6 z7 z8 z9 p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 h2n hdm1 hdmdx hdx9 hdm9
    intro a ha
    interval_cases a <;> simp only [zH,yZ,Nat.reduceAdd,Nat.reduceSub]
    · by_cases hm : dm=1 <;> by_cases hx : dx=9 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q8 h1 <;> omega
    · by_cases hm : dm=2 <;> by_cases hx : dx=8 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q9 h1 <;> omega
    · by_cases hm : dm=3 <;> by_cases hx : dx=7 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q8 q9 h1 <;> omega
    · by_cases hm : dm=4 <;> by_cases hx : dx=6 <;> simp only [hm,hx,↓reduceIte] <;> clear q7 q8 q9 h1 <;> omega
    · by_cases hm : dm=5 <;> by_cases hx : dx=5 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q8 q9 <;> omega
    · by_cases hm : dm=6 <;> by_cases hx : dx=4 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q8 q9 <;> omega
    · by_cases hm : dm=7 <;> by_cases hx : dx=3 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q8 q9 <;> omega
    · by_cases hm : dm=8 <;> by_cases hx : dx=2 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q8 q9 <;> omega
    · by_cases hm : dm=9 <;> by_cases hx : dx=1 <;> simp only [hm,hx,↓reduceIte] <;> clear q6 q7 q8 q9 <;> omega
  have hstep : ∀ a < 8,zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a ≤ zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (a+1):=by
    intro a ha
    have e1:=hint a (by omega)
    have e2:=hint (a+1) (by omega)
    suffices hle : (zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a : ℤ) ≤
        (zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (a+1) : ℤ) by exact Int.ofNat_le.1 hle
    rw [e1,e2];clear e1 e2 hint z1 z2 z3 z4 z5 z6 z7 z8 z9 h1 h2n hdm1 hdmdx hdx9 hdm9 q9
    interval_cases a <;> simp only [yZ,Nat.reduceAdd,Nat.reduceSub]
    · clear p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7;split_ifs <;> omega
    · clear p1 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q8;split_ifs <;> omega
    · clear p1 p2 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q7 q8;split_ifs <;> omega
    · clear p1 p2 p3 p5 p6 p7 p8 q1 q2 q3 q4 q6 q7 q8;split_ifs <;> omega
    · clear p1 p2 p3 p4 p6 p7 p8 q1 q2 q3 q5 q6 q7 q8;split_ifs <;> omega
    · clear p1 p2 p3 p4 p5 p7 p8 q1 q2 q4 q5 q6 q7 q8;split_ifs <;> omega
    · clear p1 p2 p3 p4 p5 p6 p8 q1 q3 q4 q5 q6 q7 q8;split_ifs <;> omega
    · clear p1 p2 p3 p4 p5 p6 p7 q2 q3 q4 q5 q6 q7 q8;split_ifs <;> omega
  have hlen8 : zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 8 ≤ n:=by
    have e8:=hint 8 (by omega)
    suffices hle : (zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 8 : ℤ) ≤ (n:ℤ) by exact Int.ofNat_le.1 hle
    rw [e8];simp only [yZ,Nat.reduceAdd,Nat.reduceSub]
    clear e8 hint hstep z1 z2 z3 z4 z5 z6 z7 z8 z9 p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 h1 hdm1 hdm9
    by_cases hm9 : dm=9 <;> by_cases hx1 : dx=1 <;> simp only [hm9,hx1,↓reduceIte] <;> omega
  have hlen : ∀ a ≤ 8,zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a ≤ n:=by
    intro a ha
    have hmono : zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 a ≤ zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 8:=by
      interval_cases a
      · exact le_trans (hstep 0 (by omega)) (le_trans (hstep 1 (by omega)) (le_trans (hstep 2 (by omega)) (le_trans (hstep 3 (by omega)) (le_trans (hstep 4 (by omega)) (le_trans (hstep 5 (by omega)) (le_trans (hstep 6 (by omega)) (hstep 7 (by omega))))))))
      · exact le_trans (hstep 1 (by omega)) (le_trans (hstep 2 (by omega)) (le_trans (hstep 3 (by omega)) (le_trans (hstep 4 (by omega)) (le_trans (hstep 5 (by omega)) (le_trans (hstep 6 (by omega)) (hstep 7 (by omega)))))))
      · exact le_trans (hstep 2 (by omega)) (le_trans (hstep 3 (by omega)) (le_trans (hstep 4 (by omega)) (le_trans (hstep 5 (by omega)) (le_trans (hstep 6 (by omega)) (hstep 7 (by omega))))))
      · exact le_trans (hstep 3 (by omega)) (le_trans (hstep 4 (by omega)) (le_trans (hstep 5 (by omega)) (le_trans (hstep 6 (by omega)) (hstep 7 (by omega)))))
      · exact le_trans (hstep 4 (by omega)) (le_trans (hstep 5 (by omega)) (le_trans (hstep 6 (by omega)) (hstep 7 (by omega))))
      · exact le_trans (hstep 5 (by omega)) (le_trans (hstep 6 (by omega)) (hstep 7 (by omega)))
      · exact le_trans (hstep 6 (by omega)) (hstep 7 (by omega))
      · exact hstep 7 (by omega)
      · exact le_refl _
    exact le_trans hmono hlen8
  refine ⟨hint,hlen,hstep,?_,?_,?_⟩
  · intro a ha1 ha2
    have ha4 : a < 4:=by omega
    clear hint hlen hstep hlen8 p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 q9 h1 h2n
    interval_cases a <;> simp only [zH,yZ,Nat.reduceAdd,Nat.reduceSub] <;> split_ifs <;> omega
  · have edm:=hint (dm - 1) (by omega)
    suffices hle : (1:ℤ) ≤ (zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (dm - 1) : ℤ) by exact Int.ofNat_le.1 hle
    rw [edm];clear edm hint hlen hstep hlen8 z1 z2 z3 z4 z5 z6 z7 z8 z9 p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 h2n
    interval_cases dm <;> simp only [yZ,Nat.reduceAdd,Nat.reduceSub,↓reduceIte] <;> split_ifs <;> omega
  · intro hdx2
    have edx:=hint (10 - dx) (by omega)
    suffices hle : (1:ℤ) ≤ (zH dm dx c0 c1 c2 c3 c4 c5 c6 c7 c8 (10 - dx) : ℤ) by exact Int.ofNat_le.1 hle
    rw [edx];clear edx hint hlen hstep hlen8 z1 z2 z3 z4 z5 z6 z7 z8 z9 p1 p2 p3 p4 p5 p6 p7 p8 q1 h2n
    interval_cases dx <;> simp only [yZ,Nat.reduceAdd,Nat.reduceSub] <;> split_ifs <;> omega
lemma qc {n:ℕ} {c:qE} (hv : qO n c) :
    1 ≤ qf c ∧ qf c ≤ qV c ∧ qV c ≤ 9 ∧
    (∀ d (_ : 1 ≤ d) (_ : d ≤ 9),(d < qf c ∨ qV c < d) → c ⟨d - 1,by omega⟩ = 0) ∧
    (∀ d (_ : 1 ≤ d) (_ : d ≤ 9),d=qf c → 1 ≤ c ⟨d - 1,by omega⟩) ∧
    (∀ d (_ : 1 ≤ d) (_ : d ≤ 9),d=qV c → 1 ≤ c ⟨d - 1,by omega⟩) ∧
    (qf c=1 → qV c=1 → 2 ≤ c 0):=by
  obtain ⟨hdm1,hdmdx,hdx9,hzero,hpdm,hpdx⟩:=ur (c8:=c 8) hv.1
  change 1 ≤ qf c at hdm1
  change qf c ≤ qV c at hdmdx
  change qV c ≤ 9 at hdx9
  refine ⟨hdm1,hdmdx,hdx9,?_,?_,?_,?_⟩
  · intro d hd1 hd9 h
    rw [← ue c hd1 hd9]
    exact hzero d hd1 hd9 h
  · intro d hd1 hd9 hd
    rw [← ue c hd1 hd9,hd]
    exact hpdm
  · intro d hd1 hd9 hd
    rw [← ue c hd1 hd9,hd]
    exact hpdx
  · intro hm1 hx1
    have hdx1 : qV c=1:=hx1
    have z2 : c 1=0:=hzero 2 (by omega) (by omega) (Or.inr (by change qV c < 2;omega))
    have z3 : c 2=0:=hzero 3 (by omega) (by omega) (Or.inr (by change qV c < 3;omega))
    have z4 : c 3=0:=hzero 4 (by omega) (by omega) (Or.inr (by change qV c < 4;omega))
    have z5 : c 4=0:=hzero 5 (by omega) (by omega) (Or.inr (by change qV c < 5;omega))
    have z6 : c 5=0:=hzero 6 (by omega) (by omega) (Or.inr (by change qV c < 6;omega))
    have z7 : c 6=0:=hzero 7 (by omega) (by omega) (Or.inr (by change qV c < 7;omega))
    have z8 : c 7=0:=hzero 8 (by omega) (by omega) (Or.inr (by change qV c < 8;omega))
    have z9 : c 8=0:=hzero 9 (by omega) (by omega) (Or.inr (by change qV c < 9;omega))
    rcases hv with ⟨hc1,_,hne⟩
    unfold qA at hc1 hne
    rw [z2,z3,z4,z5,z6,z7,z8,z9] at hc1 hne
    generalize c 0=x0 at hc1 hne ⊢
    clear hdm1 hdmdx hdx9 hzero hpdm hpdx hm1 hx1 hdx1 z2 z3 z4 z5 z6 z7 z8 z9
    omega
lemma zm {n:ℕ} {c:qE} (hv : qO n c) :
    (∀ a ≤ 8,(qd c a : ℤ) =
      (yZ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) a : ℤ) +
      (if qf c=a+1 then 1 else 0) - (if qV c=9 - a then 1 else 0)) ∧
    (∀ a ≤ 8,qd c a ≤ n) ∧
    (∀ a₁ a₂,a₁ ≤ a₂ → a₂ ≤ 8 → qd c a₁ ≤ qd c a₂) ∧
    (∀ a,a < qf c - 1 → a < 9 - qV c → qd c a=0) ∧
    1 ≤ qd c (qf c - 1) ∧
    (2 ≤ qV c → 1 ≤ qd c (10 - qV c)):=by
  obtain ⟨hdm1,hdmdx,hdx9,hzero,hpdm,hpdx⟩:=ur (c8:=c 8) hv.1
  obtain ⟨hint,hlen,hstep,ha0,hpos1,hpos2⟩ :=
    uz hv.1 hv.2.1 hdm1 hdmdx hdx9 hzero hpdm hpdx
  have hdm_eq : wp (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)=qf c:=rfl
  have hdx_eq : wm (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)=qV c:=rfl
  rw [hdm_eq] at hdm1 hdmdx hint hlen hstep ha0 hpos1 hpos2
  rw [hdx_eq] at hdmdx hdx9 hint hlen hstep ha0 hpos1 hpos2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ha;rw [yx c ha];exact hint a ha
  · intro a ha;rw [yx c ha];exact hlen a ha
  · intro a₁ a₂ h12 ha2
    induction h12 with
    | refl=>exact le_refl _
    | @step m hm ih =>
      have:=hstep m (by omega)
      rw [← yx c (by omega),← yx c (by omega)] at this
      exact le_trans (ih (by omega)) this
  · intro a ha1 ha2
    change a < qf c - 1 at ha1
    change a < 9 - qV c at ha2
    have ha8 : a ≤ 8:=by omega
    rw [yx c ha8];exact ha0 a ha1 ha2
  · rw [yx c (by omega)];exact hpos1
  · intro h2;rw [yx c (by omega)];exact hpos2 h2
lemma jh {n:ℕ} {c:qE} (hv : qO n c) {u₁ u₂ : ℕ}
    (hu1 : 1 ≤ u₁) (h12 : u₁ ≤ u₂) (hu2 : u₂ ≤ 9) : qU n c u₂ ≤ qU n c u₁:=by
  unfold qU
  have hm:=(zm hv).2.2.1 (u₁ - 1) (u₂ - 1) (by omega) (by omega)
  omega
private lemma gF (c0 c1 c2 c3 c4 c5 c6 c7 c8 u : ℕ) (hu1 : 1 ≤ u) (hu9 : u ≤ 9) :
    (yZ c0 c1 c2 c3 c4 c5 c6 c7 c8 (u - 1) : ℤ) +
      (yZ c0 c1 c2 c3 c4 c5 c6 c7 c8 (9 - u) : ℤ) =
      2*((c0+c1+c2+c3+c4+c5+c6+c7+c8 : ℕ) : ℤ):=by
  interval_cases u <;> simp only [yZ,Nat.reduceSub] <;> omega
lemma vQ {n:ℕ} {c:qE} (hv : qO n c) {u:ℕ} (hu1 : 1 ≤ u) (hu9 : u ≤ 9) :
    (qU n c u : ℤ) =
      (yZ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (9 - u) : ℤ) +
      ((n - 2*qA c : ℕ) : ℤ) -
      (if qf c=u then 1 else 0)+(if qV c=10 - u then 1 else 0):=by
  obtain ⟨hint,hlen,_⟩:=zm hv
  have hle:=hlen (u - 1) (by omega)
  have hA:=hint (u - 1) (by omega)
  have hcast : (qU n c u : ℤ)=(n:ℤ) - (qd c (u - 1) : ℤ):=by unfold qU;omega
  rw [hcast,hA]
  have hS:=gF (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) u hu1 hu9
  have h2n:=hv.2.1
  have hu_add : u - 1+1=u:=by omega
  have hu_sub : 9 - (u - 1)=10 - u:=by omega
  rw [hu_add,hu_sub]
  unfold qA at h2n ⊢
  generalize yZ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (u - 1)=s1 at hS ⊢
  generalize yZ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (9 - u)=s2 at hS ⊢
  generalize c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7+c 8=L at hS h2n ⊢
  omega
lemma qz (A B : ℕ → ℕ) {k a : ℕ}
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (ha : a ≤ 9 - k) :
    min (A a) (B (a+k)) ≤ qK A B k:=by
  interval_cases k <;> interval_cases a <;>
    simp only [qK,Nat.zero_add,Nat.reduceAdd,le_max_iff,le_refl,true_or,or_true]
lemma zI (A B : ℕ → ℕ) {k C : ℕ}
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (h : ∀ a ≤ 9 - k,min (A a) (B (a+k)) ≤ C) :
    qK A B k ≤ C:=by
  interval_cases k <;> simp only [qK,max_le_iff]
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega),h 6 (by omega),h 7 (by omega),h 8 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega),h 6 (by omega),h 7 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega),h 6 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega)⟩
  · exact ⟨h 0 (by omega),h 1 (by omega)⟩
  · exact h 0 (by omega)
lemma yy {A B : ℕ → ℕ}
    (hB : ∀ u₁ u₂,1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 9 → B u₂ ≤ B u₁)
    {k:ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) : qK A B (k+1) ≤ qK A B k:=by
  by_cases hk : k=9
  · subst hk;simp [qK]
  · apply zI A B (by omega) (by omega)
    intro a ha
    have h1 : min (A a) (B (a+(k+1))) ≤ min (A a) (B (a+k)) :=
      le_min (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (hB (a+k) (a+(k+1)) (by omega) (by omega) (by omega)))
    exact le_trans h1 (qz A B hk1 (by omega) (by omega))
def ym (c:qE) : ℕ → ℕ
  | 1=>c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7+c 8
  | 2=>c 1+c 2+c 3+c 4+c 5+c 6+c 7+c 8
  | 3=>c 2+c 3+c 4+c 5+c 6+c 7+c 8
  | 4=>c 3+c 4+c 5+c 6+c 7+c 8
  | 5=>c 4+c 5+c 6+c 7+c 8
  | 6=>c 5+c 6+c 7+c 8
  | 7=>c 6+c 7+c 8
  | 8=>c 7+c 8
  | 9=>c 8
  | _=>0
lemma qo {n:ℕ} {c:qE} (hv : qO n c)
    {k:ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ym (qB n c) k=qK (qd c) (qU n c) k:=by
  have hanti : ∀ m,1 ≤ m → m ≤ 9 → qK (qd c) (qU n c) (m+1) ≤ qK (qd c) (qU n c) m :=
    fun m hm1 hm9=>yy (fun u₁ u₂ h1 h12 h2=>jh hv h1 h12 h2) hm1 hm9
  have g10 : qK (qd c) (qU n c) 10=0:=rfl
  have happ : ∀ (i : Fin 9) (k1 k2 : ℕ),i.1+1=k1 → i.1+2=k2 →
      qB n c i=qK (qd c) (qU n c) k1 - qK (qd c) (qU n c) k2:=by
    intro i k1 k2 e1 e2;unfold qB;rw [e1,e2]
  have s0:=happ 0 1 2 rfl rfl
  have s1:=happ 1 2 3 rfl rfl
  have s2:=happ 2 3 4 rfl rfl
  have s3:=happ 3 4 5 rfl rfl
  have s4:=happ 4 5 6 rfl rfl
  have s5:=happ 5 6 7 rfl rfl
  have s6:=happ 6 7 8 rfl rfl
  have s7:=happ 7 8 9 rfl rfl
  have s8:=happ 8 9 10 rfl rfl
  generalize hG_def : qK (qd c) (qU n c)=G at hanti g10 s0 s1 s2 s3 s4 s5 s6 s7 s8 ⊢
  have g9:=hanti 9 (by omega) (by omega)
  have g8:=hanti 8 (by omega) (by omega)
  have g7:=hanti 7 (by omega) (by omega)
  have g6:=hanti 6 (by omega) (by omega)
  have g5:=hanti 5 (by omega) (by omega)
  have g4:=hanti 4 (by omega) (by omega)
  have g3:=hanti 3 (by omega) (by omega)
  have g2:=hanti 2 (by omega) (by omega)
  have g1:=hanti 1 (by omega) (by omega)
  dsimp only [Nat.reduceAdd] at g1 g2 g3 g4 g5 g6 g7 g8 g9
  clear hG_def hanti hv happ
  interval_cases k <;> simp only [ym,s0,s1,s2,s3,s4,s5,s6,s7,s8,g10] <;>
    clear s0 s1 s2 s3 s4 s5 s6 s7 s8 <;> omega
lemma yK {n:ℕ} {c:qE} (hv : qO n c)
    {k:ℕ} (hgt : qV c < k) (hk9 : k ≤ 9) : ym c k=0:=by
  obtain ⟨_,_,_,hzero,_⟩:=qc hv
  have hk2 : 2 ≤ k:=by have:=(qc hv).1;have:=(qc hv).2.1;omega
  have z2 : qV c < 2 → c 1=0:=fun h=>hzero 2 (by omega) (by omega) (Or.inr h)
  have z3 : qV c < 3 → c 2=0:=fun h=>hzero 3 (by omega) (by omega) (Or.inr h)
  have z4 : qV c < 4 → c 3=0:=fun h=>hzero 4 (by omega) (by omega) (Or.inr h)
  have z5 : qV c < 5 → c 4=0:=fun h=>hzero 5 (by omega) (by omega) (Or.inr h)
  have z6 : qV c < 6 → c 5=0:=fun h=>hzero 6 (by omega) (by omega) (Or.inr h)
  have z7 : qV c < 7 → c 6=0:=fun h=>hzero 7 (by omega) (by omega) (Or.inr h)
  have z8 : qV c < 8 → c 7=0:=fun h=>hzero 8 (by omega) (by omega) (Or.inr h)
  have z9 : qV c < 9 → c 8=0:=fun h=>hzero 9 (by omega) (by omega) (Or.inr h)
  clear hzero hv
  generalize qV c=dx at hgt z2 z3 z4 z5 z6 z7 z8 z9
  interval_cases k <;> simp only [ym] <;> (
    generalize c 1=x1 at z2 ⊢;generalize c 2=x2 at z3 ⊢
    generalize c 3=x3 at z4 ⊢;generalize c 4=x4 at z5 ⊢
    generalize c 5=x5 at z6 ⊢;generalize c 6=x6 at z7 ⊢
    generalize c 7=x7 at z8 ⊢;generalize c 8=x8 at z9 ⊢
    omega)
lemma vE {n:ℕ} {c:qE} (hv : qO n c) (hv' : qO n (qB n c)) :
    qV (qB n c) ≤ max (10 - qf c) (qV c):=by
  by_cases hle : qV (qB n c) ≤ max (10 - qf c) (qV c)
  · exact hle
  · exfalso
    set dx1:=qV (qB n c)
    obtain ⟨_,_,hdx1_9,_,_,hpdx1,_⟩:=qc hv'
    have hpos:=hpdx1 dx1 (by omega) hdx1_9 rfl
    obtain ⟨_,_,hmono,ha0,_⟩:=zm hv
    have hA0 : qd c (9 - dx1)=0:=ha0 (9 - dx1) (by omega) (by omega)
    have hGle : qK (qd c) (qU n c) dx1 ≤ qd c (9 - dx1):=by
      apply zI _ _ (by omega) hdx1_9
      intro a ha
      exact le_trans (Nat.min_le_left _ _) (hmono a (9 - dx1) ha (by omega))
    rw [hA0] at hGle
    have hstep : qB n c ⟨dx1 - 1,by omega⟩ ≤ qK (qd c) (qU n c) dx1:=by
      unfold qB;dsimp;have hk : dx1 - 1+1=dx1:=by omega
      rw [hk];exact Nat.sub_le _ _
    omega
lemma w6 {n:ℕ} {c:qE} (hv : qO n c) (hz : 1 ≤ n - 2*qA c) :
    1 ≤ qU n c 9:=by
  have hb:=vQ hv (u:=9) (by omega) (by omega)
  obtain ⟨hdm1,hdmdx,hdx9,_,_,hpdx,_⟩:=qc hv
  simp only [yZ,Nat.reduceSub] at hb
  generalize n - 2*qA c=zd at hz hb
  generalize qU n c 9=b9 at hb ⊢
  by_cases hm9 : qf c=9
  · have hdx9_eq : qV c=9:=by omega
    have hnx1 : qV c ≠ 1:=by omega
    rw [if_pos hm9,if_neg hnx1] at hb
    have hc8:=hpdx 9 (by omega) (by omega) hdx9_eq.symm
    change 1 ≤ c 8 at hc8
    generalize c 8=x8 at hb hc8
    clear hv hpdx hm9 hdx9_eq hnx1 hdm1 hdmdx hdx9
    omega
  · rw [if_neg hm9] at hb
    by_cases hx1 : qV c=1
    · rw [if_pos hx1] at hb
      generalize c 8=x8 at hb
      clear hv hpdx hm9 hx1 hdm1 hdmdx hdx9
      omega
    · rw [if_neg hx1] at hb
      generalize c 8=x8 at hb
      clear hv hpdx hm9 hx1 hdm1 hdmdx hdx9
      omega
lemma yf {n:ℕ} {c:qE} (hv : qO n c)
    (hv' : qO n (qB n c)) (hz : 1 ≤ n - 2*qA c) :
    max (10 - qf c) (qV c - 1) ≤ qV (qB n c):=by
  have hb9:=w6 hv hz
  have hBpos : ∀ u,1 ≤ u → u ≤ 9 → 1 ≤ qU n c u :=
    fun u hu1 hu9=>le_trans hb9 (jh hv hu1 hu9 (by omega))
  obtain ⟨hdm1,_,hdx9,_⟩:=qc hv
  obtain ⟨_,_,_,_,hAp1,hAp2⟩:=zm hv
  apply max_le
  · by_cases hle : 10 - qf c ≤ qV (qB n c)
    · exact hle
    · exfalso
      have hk9 : 10 - qf c ≤ 9:=by omega
      have hg0 : qK (qd c) (qU n c) (10 - qf c)=0:=by
        rw [← qo hv (by omega) hk9]
        exact yK hv' (by omega) hk9
      have hm:=qz (qd c) (qU n c) (k:=10 - qf c) (a:=qf c - 1)
        (by omega) hk9 (by omega)
      have hBp:=hBpos (qf c - 1+(10 - qf c)) (by omega) (by omega)
      omega
  · by_cases hx2 : 2 ≤ qV c
    · by_cases hle : qV c - 1 ≤ qV (qB n c)
      · exact hle
      · exfalso
        have hk9 : qV c - 1 ≤ 9:=by omega
        have hg0 : qK (qd c) (qU n c) (qV c - 1)=0:=by
          rw [← qo hv (by omega) hk9]
          exact yK hv' (by omega) hk9
        have hm:=qz (qd c) (qU n c) (k:=qV c - 1) (a:=10 - qV c)
          (by omega) hk9 (by omega)
        have hAp:=hAp2 hx2
        have hBp:=hBpos (10 - qV c+(qV c - 1)) (by omega) (by omega)
        omega
    · omega
lemma wb {n:ℕ} {c:qE} (hv : qO n c)
    (hz0 : n=2*qA c)
    (heq5 : (qf c=5)=(qV c=5)) : qA c ≤ qA (qB n c):=by
  have hts : qA (qB n c)=ym (qB n c) 1:=rfl
  rw [hts,qo hv (by omega) (by omega)]
  have hm:=qz (qd c) (qU n c) (k:=1) (a:=4) (by omega) (by omega) (by omega)
  change min (qd c 4) (qU n c 5) ≤ qK (qd c) (qU n c) 1 at hm
  have hA4:=(zm hv).1 4 (by omega)
  have hB5:=vQ hv (u:=5) (by omega) (by omega)
  have hs4 : yZ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) 4=qA c:=rfl
  rw [hs4] at hA4 hB5
  have hiff : (qf c=5) ↔ (qV c=5):=Eq.to_iff heq5
  generalize qd c 4=a4 at hm hA4
  generalize qU n c 5=b5 at hm hB5
  generalize qK (qd c) (qU n c) 1=g1 at hm ⊢
  rw [hz0,Nat.sub_self] at hB5
  generalize qA c=vs at hA4 hB5 ⊢
  by_cases h5 : qf c=5
  · have hx5 : qV c=5:=hiff.1 h5
    simp only [Nat.reduceAdd,Nat.reduceSub,h5,hx5,↓reduceIte] at hA4 hB5
    clear hv hz0 heq5 hts hs4 hiff h5 hx5
    omega
  · have hx5 : qV c ≠ 5:=fun h=>h5 (hiff.2 h)
    simp only [Nat.reduceAdd,Nat.reduceSub,h5,hx5,↓reduceIte] at hA4 hB5
    clear hv hz0 heq5 hts hs4 hiff h5 hx5
    omega
inductive qR (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : qR α)
def uE {α : Type} : qR α → qR α → qR α
  | .empty,.empty=>.node .empty .empty
  | .empty,.leaf v=>.node .empty (.leaf v)
  | .empty,.node c d=>.node .empty (.node c d)
  | .leaf u,.empty=>.node (.leaf u) .empty
  | .leaf u,.leaf v=>.node (.leaf u) (.leaf v)
  | .leaf u,.node c d=>.node (.leaf u) (.node c d)
  | .node a b,.empty=>.node (.node a b) .empty
  | .node a b,.leaf v=>.node (.node a b) (.leaf v)
  | .node a b,.node c d=>.node (.node a b) (.node c d)
@[simp] lemma wZ {α : Type} (l r : qR α) : uE l r = .node l r:=by
  cases l <;> cases r <;> rfl
def zW {α β : Type} (t : qR α) (k : qR α → β) : β :=
  match t with
  | .empty=>k .empty
  | .leaf v=>k (.leaf v)
  | .node l r=>k (.node l r)
@[simp] lemma yD {α β : Type} (t : qR α) (k : qR α → β) :
    zW t k=k t:=by
  cases t <;> rfl
def qg {α : Type} (defVal : α) : Nat → Nat → qR α → α
  | _,_,.empty=>defVal
  | 0,_,.leaf v=>v
  | d+1,idx,.node l r =>
    if Nat.beq (idx&&&1) 0 then qg defVal d (idx>>>1) l
    else qg defVal d (idx>>>1) r
  | _,_,_=>defVal
def ja {α : Type} (v : α) : Nat → Nat → qR α → qR α
  | 0,_,_=>.leaf v
  | d+1,idx,.node l r =>
    if Nat.beq (idx&&&1) 0 then uE (ja v d (idx>>>1) l) r
    else uE l (ja v d (idx>>>1) r)
  | d+1,idx,_ =>
    if Nat.beq (idx&&&1) 0 then uE (ja v d (idx>>>1) .empty) .empty
    else uE .empty (ja v d (idx>>>1) .empty)
def yp {α : Type} (d:Nat) : Nat → List α → qR α → qR α
  | _,[],t=>t
  | i,x :: xs,t =>
    zW (ja x d i t) fun t'=>yp d (i+1) xs t'
def qS {α : Type} (d:Nat) (xs : List α) : qR α :=
  yp d 0 xs .empty
def w1 {α : Type} (P : α → Prop) : qR α → Prop
  | .empty=>True
  | .leaf v=>P v
  | .node l r=>w1 P l ∧ w1 P r
lemma yk {α : Type} {P : α → Prop} {v : α} (hv : P v) :
    ∀ (d idx : Nat) {t : qR α},w1 P t → w1 P (ja v d idx t)
  | 0,_,_,_=>hv
  | d+1,idx,.node l r,⟨hl,hr⟩=>by
    unfold ja
    split_ifs <;> simp only [wZ,w1]
    · exact ⟨yk hv d (idx>>>1) hl,hr⟩
    · exact ⟨hl,yk hv d (idx>>>1) hr⟩
  | d+1,idx,.empty,_=>by
    unfold ja
    split_ifs <;> simp only [wZ,w1]
    · exact ⟨yk hv d (idx>>>1) trivial,trivial⟩
    · exact ⟨trivial,yk hv d (idx>>>1) trivial⟩
  | d+1,idx,.leaf _,_=>by
    unfold ja
    split_ifs <;> simp only [wZ,w1]
    · exact ⟨yk hv d (idx>>>1) trivial,trivial⟩
    · exact ⟨trivial,yk hv d (idx>>>1) trivial⟩
lemma yM {α : Type} (defVal : α) (d j : Nat) :
    qg defVal d j .empty=defVal:=by
  cases d <;> rfl
@[simp] lemma yI {α : Type} (defVal : α) (d j : Nat) (l r : qR α) :
    qg defVal (d+1) j (.node l r) =
      if Nat.beq (j&&&1) 0 then qg defVal d (j>>>1) l else qg defVal d (j>>>1) r:=rfl
lemma jD {α : Type} {P : α → Prop} {defVal : α} (hd : P defVal) :
    ∀ (d idx : Nat) {t : qR α},w1 P t → P (qg defVal d idx t)
  | d,idx,.empty,_=>by rw [yM];exact hd
  | 0,_,.leaf _,hv=>hv
  | _+1,_,.leaf _,_=>hd
  | 0,_,.node _ _,_=>hd
  | d+1,idx,.node l r,⟨hl,hr⟩=>by
    rw [yI]
    split_ifs
    · exact jD hd d (idx>>>1) hl
    · exact jD hd d (idx>>>1) hr
private lemma wT (x K : Nat) (hK : 0 < K) :
    x % (2*K) % 2=x % 2 ∧
    x % (2*K) / 2=x / 2 % K ∧
    x % (2*K)=2*(x / 2 % K)+x % 2:=by
  set q:=x / (2*K)
  set r:=x % (2*K)
  have hr_lt : r < 2*K:=Nat.mod_lt x (by omega)
  have hdiv0 : 2*(K*q)+r=x:=by
    have h:=Nat.div_add_mod x (2*K)
    dsimp [q,r]
    linarith
  have hq : x / 2=K*q+r / 2:=by
    generalize K*q=M at hdiv0 ⊢
    omega
  have hm : x / 2 % K=r / 2:=by
    rw [hq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have hm2 : r % 2=x % 2:=by
    generalize K*q=M at hdiv0
    omega
  exact ⟨hm2,hm.symm,by rw [hm];omega⟩
private lemma y9 {i j d : Nat} :
    i % 2 ^ (d+1)=j % 2 ^ (d+1) ↔
      (i&&&1)=(j&&&1) ∧ (i>>>1) % 2 ^ d=(j>>>1) % 2 ^ d:=by
  rw [Nat.and_one_is_mod,Nat.and_one_is_mod,Nat.shiftRight_one,Nat.shiftRight_one,pow_succ']
  have hK : 0 < 2 ^ d:=Nat.two_pow_pos d
  obtain ⟨hi_m,hi_d,hi_eq⟩:=wT i (2 ^ d) hK
  obtain ⟨hj_m,hj_d,hj_eq⟩:=wT j (2 ^ d) hK
  constructor
  · intro h
    have hm2 : i % (2*2 ^ d) % 2=j % (2*2 ^ d) % 2:=congrArg (· % 2) h
    have hd2 : i % (2*2 ^ d) / 2=j % (2*2 ^ d) / 2:=congrArg (· / 2) h
    omega
  · rintro ⟨hm2,hd2⟩
    omega
lemma wO {α : Type} (defVal v : α) :
    ∀ (d i j : Nat) (t : qR α),
      qg defVal d j (ja v d i t) =
        if i % 2 ^ d=j % 2 ^ d then v else qg defVal d j t
  | 0,i,j,t=>by
    simp [ja,qg,pow_zero,Nat.mod_one]
  | d+1,i,j,.node l r=>by
    simp only [ja,wZ,y9,Nat.beq_eq]
    by_cases hi0 : (i&&&1)=0 <;> by_cases hj0 : (j&&&1)=0
    · rw [if_pos hi0];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,wO defVal v d (i>>>1) (j>>>1) l,hi0,true_and]
    · rw [if_pos hi0,if_neg (fun h=>hj0 (h.1.symm.trans hi0))];simp only [yI,Nat.beq_eq,hj0,↓reduceIte]
    · rw [if_neg hi0,if_neg (fun h=>hi0 (h.1.trans hj0))];simp only [yI,Nat.beq_eq,hj0,↓reduceIte]
    · rw [if_neg hi0];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,wO defVal v d (i>>>1) (j>>>1) r]
      have hi1 : (i&&&1)=1:=by rw [Nat.and_one_is_mod] at hi0 ⊢;omega
      have hj1 : (j&&&1)=1:=by rw [Nat.and_one_is_mod] at hj0 ⊢;omega
      simp [hi1,hj1]
  | d+1,i,j,.empty=>by
    simp only [ja,wZ,y9,Nat.beq_eq]
    by_cases hi0 : (i&&&1)=0 <;> by_cases hj0 : (j&&&1)=0
    · rw [if_pos hi0];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,wO defVal v d (i>>>1) (j>>>1) .empty,yM,hi0,true_and]
    · rw [if_pos hi0,if_neg (fun h=>hj0 (h.1.symm.trans hi0))];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,yM]
    · rw [if_neg hi0,if_neg (fun h=>hi0 (h.1.trans hj0))];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,yM]
    · rw [if_neg hi0];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,wO defVal v d (i>>>1) (j>>>1) .empty,yM]
      have hi1 : (i&&&1)=1:=by rw [Nat.and_one_is_mod] at hi0 ⊢;omega
      have hj1 : (j&&&1)=1:=by rw [Nat.and_one_is_mod] at hj0 ⊢;omega
      simp [hi1,hj1]
  | d+1,i,j,.leaf u=>by
    have hb : qg defVal (d+1) j (.leaf u)=defVal:=rfl
    rw [hb]
    simp only [ja,wZ,y9,Nat.beq_eq]
    by_cases hi0 : (i&&&1)=0 <;> by_cases hj0 : (j&&&1)=0
    · rw [if_pos hi0];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,wO defVal v d (i>>>1) (j>>>1) .empty,yM,hi0,true_and]
    · rw [if_pos hi0,if_neg (fun h=>hj0 (h.1.symm.trans hi0))];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,yM]
    · rw [if_neg hi0,if_neg (fun h=>hi0 (h.1.trans hj0))];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,yM]
    · rw [if_neg hi0];simp only [yI,Nat.beq_eq,hj0,↓reduceIte,wO defVal v d (i>>>1) (j>>>1) .empty,yM]
      have hi1 : (i&&&1)=1:=by rw [Nat.and_one_is_mod] at hi0 ⊢;omega
      have hj1 : (j&&&1)=1:=by rw [Nat.and_one_is_mod] at hj0 ⊢;omega
      simp [hi1,hj1]
lemma wo {α : Type} (defVal : α) (d:Nat) :
    ∀ (i:Nat) (xs : List α) (t : qR α) (j:Nat),
      i+xs.length ≤ 2 ^ d → j < 2 ^ d →
      qg defVal d j (yp d i xs t) =
        if i ≤ j ∧ j < i+xs.length then xs.getD (j - i) defVal
        else qg defVal d j t
  | _,[],_,_,_,_=>by simp [yp]
  | i,x :: xs,t,j,hlen,hj=>by
    simp only [yp,yD,List.length_cons] at hlen ⊢
    rw [wo defVal d (i+1) xs _ j (by omega) hj,wO]
    have hi_lt : i < 2 ^ d:=by omega
    rw [Nat.mod_eq_of_lt hi_lt,Nat.mod_eq_of_lt hj]
    by_cases hij : j=i
    · subst hij
      simp
    · by_cases hrange : i+1 ≤ j ∧ j < i+1+xs.length
      · rw [if_pos hrange]
        have hr2 : i ≤ j ∧ j < i+(xs.length+1):=⟨by omega,by omega⟩
        rw [if_pos hr2]
        obtain ⟨k,hk⟩ : ∃ k,j - i=k+1:=⟨j - (i+1),by omega⟩
        have hk' : j - (i+1)=k:=by omega
        rw [hk,hk',List.getD_cons_succ]
      · rw [if_neg hrange]
        have hr2 : ¬ (i ≤ j ∧ j < i+(xs.length+1)):=by omega
        rw [if_neg hr2,if_neg (Ne.symm hij)]
lemma uW {α : Type} (defVal : α) {d:Nat} {xs : List α}
    (hlen : xs.length ≤ 2 ^ d) {j:Nat} (hj : j < 2 ^ d) :
    qg defVal d j (qS d xs)=xs.getD j defVal:=by
  unfold qS
  rw [wo defVal d 0 xs .empty j (by omega) hj,yM]
  simp only [Nat.zero_le,Nat.zero_add,Nat.sub_zero,true_and]
  by_cases h : j < xs.length
  · rw [if_pos h]
  · rw [if_neg h,List.getD_eq_default _ _ (by omega)]
structure Aff where
  p : Nat
  m : Nat
def w4 (p m : Nat) : Aff :=
  if Nat.beq p 0 then
    if Nat.beq m 0 then ⟨0,0⟩ else ⟨0,m⟩
  else
    if Nat.beq m 0 then ⟨p,0⟩ else ⟨p,m⟩
@[simp] lemma wz (p m : Nat) : w4 p m=⟨p,m⟩:=by
  unfold w4
  by_cases hp : p=0 <;> by_cases hm : m=0 <;> simp [hp,hm]
def y3 (c:Int) : Aff :=
  match c with
  | .ofNat a=>⟨a,0⟩
  | .negSucc a=>⟨0,a+1⟩
def gE (j:Nat) : Aff:=⟨1<<<(16*(j+1)),0⟩
def zF (a b : Aff) : Aff:=w4 (a.p+b.p) (a.m+b.m)
def yj (l r : Aff) : Aff:=w4 (r.p+l.m) (r.m+l.p)
def zq (e:Aff) (k:Int) : Aff:=zF e (y3 k)
def zqP (e:Aff) (k:Nat) : Aff:=w4 (e.p+k) e.m
def zqM (e:Aff) (k:Nat) : Aff:=w4 e.p (e.m+k)
def ko (e:Aff) : Aff:=w4 (2*e.p) (2*e.m)
def B16 : Nat:=65536
def G51 : Nat:=0x800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000
def gMask : Nat → Nat
  | 0=>0
  | k+1=>32768+B16*gMask k
private lemma g51_eq : G51=gMask 51:=by decide
def qp : Nat → Nat → Nat → Prop
  | 0,_,x=>x=0
  | k+1,M,x=>x % B16 ≤ M ∧ qp k M (x / B16)
def qr (v : Nat → Int) : Nat → Nat → Nat → Int
  | 0,_,_=>0
  | k+1,j,x=>((x % B16 : Nat) : Int)*v j+qr v k (j+1) (x / B16)
def qh (v : Nat → Int) (x:Nat) : Int :=
  ((x % B16 : Nat) : Int)+qr v 50 0 (x / B16)
def qb (v : Nat → Int) (e:Aff) : Int :=
  qh v e.p - qh v e.m
def qI (M:Nat) (e:Aff) : Prop :=
  qp 51 M e.p ∧ qp 51 M e.m
lemma zG (k M : Nat) : qp k M 0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ⟨by simp,by simpa using ih⟩
lemma yW (v : Nat → Int) (k j : Nat) : qr v k j 0=0:=by
  induction k generalizing j with
  | zero=>rfl
  | succ k ih=>simp [qr,ih]
@[simp] lemma wW (v : Nat → Int) : qh v 0=0:=by
  simp [qh,yW]
lemma vO {k M₁ M₂ x : Nat} (hle : M₁ ≤ M₂) (h : qp k M₁ x) :
    qp k M₂ x:=by
  induction k generalizing x with
  | zero=>exact h
  | succ k ih=>exact ⟨le_trans h.1 hle,ih h.2⟩
lemma qC {M₁ M₂ : Nat} {e:Aff} (hle : M₁ ≤ M₂) (h : qI M₁ e) :
    qI M₂ e :=
  ⟨vO hle h.1,vO hle h.2⟩
private lemma wc {x y M₁ M₂ : Nat}
    (hx : x % B16 ≤ M₁) (hy : y % B16 ≤ M₂) (hsum : M₁ + M₂ < B16) :
    (x+y) % B16=x % B16+y % B16 ∧ (x+y) / B16=x / B16+y / B16:=by
  have hx0:=Nat.div_add_mod x B16
  have hy0:=Nat.div_add_mod y B16
  unfold B16 at *
  omega
lemma yH {k M₁ M₂ x y : Nat} (hsum : M₁ + M₂ < B16)
    (hx : qp k M₁ x) (hy : qp k M₂ y) :
    qp k (M₁ + M₂) (x+y):=by
  induction k generalizing x y with
  | zero=>simp [qp] at hx hy ⊢;omega
  | succ k ih =>
    obtain ⟨hxm,hxd⟩:=hx
    obtain ⟨hym,hyd⟩:=hy
    obtain ⟨hm,hd⟩:=wc hxm hym hsum
    exact ⟨by rw [hm];omega,by rw [hd];exact ih hxd hyd⟩
lemma vw (v : Nat → Int) :
    ∀ {k M₁ M₂ x y : Nat} (j:Nat),
      M₁ + M₂ < B16 → qp k M₁ x → qp k M₂ y →
      qr v k j (x+y)=qr v k j x+qr v k j y
  | 0,_,_,_,_,_,_,_,_=>by simp [qr]
  | k+1,_,_,x,y,j,hsum,⟨hxm,hxd⟩,⟨hym,hyd⟩=>by
    obtain ⟨hm,hd⟩:=wc hxm hym hsum
    simp only [qr,hm,hd,vw v (j+1) hsum hxd hyd]
    push_cast;ring
lemma yG (v : Nat → Int) {M₁ M₂ x y : Nat}
    (hsum : M₁ + M₂ < B16) (hx : qp 51 M₁ x) (hy : qp 51 M₂ y) :
    qh v (x+y)=qh v x+qh v y:=by
  obtain ⟨hxm,hxd⟩:=hx
  obtain ⟨hym,hyd⟩:=hy
  obtain ⟨hm,hd⟩:=wc hxm hym hsum
  simp only [qh,hm,hd,vw v 0 hsum hxd hyd]
  push_cast;ring
private lemma jK {w x M : Nat} (hx : x % B16 ≤ M) (hw : w*M < B16) :
    (w*x) % B16=w*(x % B16) ∧ (w*x) / B16=w*(x / B16):=by
  have hx0:=Nat.div_add_mod x B16
  have hwx : w*(x % B16) ≤ w*M:=Nat.mul_le_mul_left w hx
  have hlt : w*(x % B16) < B16:=lt_of_le_of_lt hwx hw
  have heq : w*x=B16*(w*(x / B16))+w*(x % B16):=by
    calc w*x=w*(B16*(x / B16)+x % B16):=by rw [hx0]
      _=B16*(w*(x / B16))+w*(x % B16):=by ring
  unfold B16 at *
  omega
lemma y1 {k w M x : Nat} (hw : w*M < B16) (hx : qp k M x) :
    qp k (w*M) (w*x):=by
  induction k generalizing x with
  | zero=>simp [qp] at hx ⊢;simp [hx]
  | succ k ih =>
    obtain ⟨hxm,hxd⟩:=hx
    obtain ⟨hm,hd⟩:=jK hxm hw
    exact ⟨by rw [hm];exact Nat.mul_le_mul_left w hxm,by rw [hd];exact ih hxd⟩
lemma vj (v : Nat → Int) :
    ∀ {k w M x : Nat} (j:Nat),
      w*M < B16 → qp k M x →
      qr v k j (w*x)=(w:Int)*qr v k j x
  | 0,_,_,_,_,_,_=>by simp [qr]
  | k+1,w,_,x,j,hw,⟨hxm,hxd⟩=>by
    obtain ⟨hm,hd⟩:=jK hxm hw
    simp only [qr,hm,hd,vj v (j+1) hw hxd]
    push_cast;ring
lemma y2 (v : Nat → Int) {w M x : Nat}
    (hw : w*M < B16) (hx : qp 51 M x) :
    qh v (w*x)=(w:Int)*qh v x:=by
  obtain ⟨hxm,hxd⟩:=hx
  obtain ⟨hm,hd⟩:=jK hxm hw
  simp only [qh,hm,hd,vj v 0 hw hxd]
  push_cast;ring
lemma vy (v : Nat → Int) {c:Int} {M:Nat} (hc : c.natAbs ≤ M) (hM : M < B16) :
    qI M (y3 c) ∧ qb v (y3 c)=c:=by
  cases c with
  | ofNat a =>
    have ha : a ≤ M:=hc
    have haB : a < B16:=lt_of_le_of_lt ha hM
    have hmod : a % B16=a:=Nat.mod_eq_of_lt haB
    have hdiv : a / B16=0:=Nat.div_eq_of_lt haB
    refine ⟨⟨⟨by dsimp [y3];rw [hmod];exact ha,by dsimp [y3];rw [hdiv];exact zG 50 M⟩,zG 51 M⟩,?_⟩
    have h0 : qh v 0=0:=wW v
    have hp : qh v a=(a:Int):=by
      unfold qh
      rw [hmod,hdiv,yW,add_zero]
    dsimp [y3,qb]
    rw [hp,h0];ring
  | negSucc a =>
    have ha : a+1 ≤ M:=hc
    have haB : a+1 < B16:=lt_of_le_of_lt ha hM
    have hmod : (a+1) % B16=a+1:=Nat.mod_eq_of_lt haB
    have hdiv : (a+1) / B16=0:=Nat.div_eq_of_lt haB
    refine ⟨⟨zG 51 M,⟨by dsimp [y3];rw [hmod];exact ha,by dsimp [y3];rw [hdiv];exact zG 50 M⟩⟩,?_⟩
    have h0 : qh v 0=0:=wW v
    have hm : qh v (a+1)=(a+1 : Int):=by
      unfold qh
      rw [hmod,hdiv,yW,add_zero]
      push_cast;rfl
    dsimp [y3,qb]
    rw [h0,hm]
    omega
private lemma jv :
    ∀ (k t : Nat) (v : Nat → Int) (j:Nat),
      t < k →
      qp k 1 (B16 ^ t) ∧ qr v k j (B16 ^ t)=v (j+t)
  | 0,_,_,_,ht=>by omega
  | k+1,0,v,j,_=>by
    have hmod : (1:Nat) % B16=1:=by decide
    have hdiv : (1:Nat) / B16=0:=by decide
    refine ⟨⟨by rw [pow_zero,hmod],by rw [pow_zero,hdiv];exact zG k 1⟩,?_⟩
    rw [pow_zero]
    unfold qr
    rw [hmod,hdiv,yW];simp
  | k+1,t+1,v,j,ht=>by
    have hmod : B16 ^ (t+1) % B16=0:=by rw [pow_succ'];exact Nat.mul_mod_right B16 (B16 ^ t)
    have hdiv : B16 ^ (t+1) / B16=B16 ^ t:=by
      rw [pow_succ'];exact Nat.mul_div_right (B16 ^ t) (by decide : 0 < B16)
    obtain ⟨hb,he⟩:=jv k t v (j+1) (by omega)
    refine ⟨⟨by rw [hmod];exact Nat.zero_le 1,by rw [hdiv];exact hb⟩,?_⟩
    simp only [qr,hmod,hdiv,he]
    have hjt : j+1+t=j+(t+1):=by omega
    rw [hjt];ring
lemma kQ (v : Nat → Int) {j:Nat} (hj : j < 50) :
    qI 1 (gE j) ∧ qb v (gE j)=v j:=by
  have hsh : (1<<<(16*(j+1)))=B16 ^ (j+1):=by
    rw [Nat.shiftLeft_eq,one_mul,pow_mul]
    rfl
  have hmod : B16 ^ (j+1) % B16=0:=by rw [pow_succ'];exact Nat.mul_mod_right B16 (B16 ^ j)
  have hdiv : B16 ^ (j+1) / B16=B16 ^ j:=by
    rw [pow_succ'];exact Nat.mul_div_right (B16 ^ j) (by decide : 0 < B16)
  obtain ⟨hb,he⟩:=jv 50 j v 0 hj
  refine ⟨⟨⟨by dsimp [gE];rw [hsh,hmod];exact Nat.zero_le 1,by dsimp [gE];rw [hsh,hdiv];exact hb⟩,zG 51 1⟩,?_⟩
  have h0 : qh v 0=0:=wW v
  have hp : qh v (1<<<(16*(j+1)))=v j:=by
    unfold qh
    rw [hsh,hmod,hdiv,he,Nat.zero_add];simp
  dsimp [gE,qb]
  rw [hp,h0,sub_zero]
lemma qj (v : Nat → Int) {M₁ M₂ : Nat} {a b : Aff}
    (hsum : M₁ + M₂ < B16) (ha : qI M₁ a) (hb : qI M₂ b) :
    qI (M₁ + M₂) (zF a b) ∧ qb v (zF a b)=qb v a+qb v b:=by
  simp only [zF,wz,qI,qb]
  refine ⟨⟨yH hsum ha.1 hb.1,yH hsum ha.2 hb.2⟩,?_⟩
  rw [yG v hsum ha.1 hb.1,yG v hsum ha.2 hb.2]
  ring
lemma jF (v : Nat → Int) {M₁ M₂ : Nat} {l r : Aff}
    (hsum : M₂ + M₁ < B16) (hl : qI M₁ l) (hr : qI M₂ r) :
    qI (M₂ + M₁) (yj l r) ∧ qb v (yj l r)=qb v r - qb v l:=by
  simp only [yj,wz,qI,qb]
  refine ⟨⟨yH hsum hr.1 hl.2,yH hsum hr.2 hl.1⟩,?_⟩
  rw [yG v hsum hr.1 hl.2,yG v hsum hr.2 hl.1]
  ring
lemma kf (v : Nat → Int) {M:Nat} {e:Aff}
    (h2 : 2*M < B16) (he : qI M e) :
    qI (2*M) (ko e) ∧ qb v (ko e)=2*qb v e:=by
  simp only [ko,wz,qI,qb]
  refine ⟨⟨y1 h2 he.1,y1 h2 he.2⟩,?_⟩
  rw [y2 v h2 he.1,y2 v h2 he.2]
  ring
lemma zc (v : Nat → Int) {M K : Nat} {e:Aff} {k:Int}
    (hsum : M+K < B16) (hk : k.natAbs ≤ K) (he : qI M e) :
    qI (M+K) (zq e k) ∧ qb v (zq e k)=qb v e+k:=by
  have hkB : K < B16:=by omega
  obtain ⟨hbk,hek⟩:=vy v hk hkB
  obtain ⟨hba,hea⟩:=qj v hsum he hbk
  exact ⟨hba,by unfold zq;rw [hea,hek]⟩
lemma uP {v : Nat → Int} {l r : Aff}
    (hl : qI 32 l) (hr : qI 32 r) (hle : qb v l ≤ qb v r) :
    qI 64 (yj l r) ∧ 0 ≤ qb v (yj l r):=by
  obtain ⟨hb,he⟩:=jF v (by decide : 32+32 < B16) hl hr
  exact ⟨hb,by linarith⟩
private lemma zqP_eq (e:Aff) (k:Nat) : zqP e k=zq e (k:Int):=by
  unfold zqP zq zF y3;simp
private lemma zqP_1 (e:Aff) : zqP e 1=zq e 1:=by
  simpa using zqP_eq e 1
private lemma zqP_2 (e:Aff) : zqP e 2=zq e 2:=by
  simpa using zqP_eq e 2
private lemma zqM_eq (e:Aff) (k:Nat) : zqM e k=zq e (-(k:Int)):=by
  cases k with
  | zero => unfold zqM zq zF y3;simp
  | succ k =>
    have hneg : (-((k+1 : Nat) : Int))=Int.negSucc k:=by omega
    unfold zqM zq zF;rw [hneg];simp [y3]
private lemma zqM_1 (e:Aff) : zqM e 1=zq e (-1):=by
  simpa using zqM_eq e 1
private lemma gMask_succ (k : Nat) : gMask (k+1)=32768+65536*gMask k:=rfl
private lemma qp_le_gMask :
    ∀ {k M x : Nat}, M < 32768 → qp k M x → x ≤ gMask k
  | 0,_,_,_,hx => by simp [qp] at hx;omega
  | k+1,M,x,hM,⟨hx0,hxd⟩ => by
    have hih:=qp_le_gMask hM hxd
    have hdm:=Nat.div_add_mod x B16
    rw [gMask_succ]
    dsimp only [B16] at hdm hx0 hih
    omega
private lemma gMask_bit : ∀ (k i : Nat), i < k → (gMask k).testBit (16*i+15)=true
  | 0,_,hi => by omega
  | k+1,0,_ => by
    unfold gMask B16 Nat.testBit
    rw [Nat.shiftRight_eq_div_pow,Nat.and_comm 1 _,Nat.and_one_is_mod]
    have h1 : (32768+65536*gMask k) / 2 ^ 15 % 2=1:=by omega
    rw [h1];rfl
  | k+1,i+1,hi => by
    have h16 : 16*(i+1)+15=16+(16*i+15):=by omega
    rw [h16,← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow]
    have hdiv : gMask (k+1) / 2 ^ 16=gMask k:=by rw [gMask_succ];omega
    rw [hdiv]
    exact gMask_bit k i (by omega)
private lemma testBit_15 (hi lo : Nat) (hlo : lo < 65536)
    (hb : (65536*hi+lo).testBit 15=true) : 32768 ≤ lo:=by
  unfold Nat.testBit at hb
  rw [Nat.shiftRight_eq_div_pow,Nat.and_comm 1 _,Nat.and_one_is_mod] at hb
  by_contra hlt
  have hz : (65536*hi+lo) / 2 ^ 15 % 2=0:=by omega
  rw [hz] at hb
  cases hb
private lemma swar_lanes :
    ∀ (k : Nat) {M p m : Nat}, M < 32768 → qp k M p → qp k M m →
      (∀ i < k, ((m+gMask k) - p).testBit (16*i+15)=true) →
      ∀ (v : Nat → Int) (j : Nat), (∀ t, 0 ≤ v t) → qr v k j p ≤ qr v k j m
  | 0,_,_,_,_,_,_,_,_,_,_ => le_refl 0
  | k+1,M,p,m,hM,⟨hp0,hpd⟩,⟨hm0,hmd⟩,hbits,v,j,hv => by
    have hp_le : p / B16 ≤ gMask k:=qp_le_gMask hM hpd
    set lo:=m % B16+32768 - p % B16
    set hi:=m / B16+gMask k - p / B16
    have hlo_lt : lo < 65536:=by dsimp only [lo,B16] at hp0 hm0 ⊢;omega
    have hd_eq : (m+gMask (k+1)) - p=65536*hi+lo:=by
      have hp_dm:=Nat.div_add_mod p B16
      have hm_dm:=Nat.div_add_mod m B16
      rw [gMask_succ]
      dsimp only [hi,lo,B16] at hp_dm hm_dm hp0 hm0 hp_le ⊢
      omega
    have hb0 : (65536*hi+lo).testBit 15=true:=by
      have:=hbits 0 (by omega);simpa [hd_eq] using this
    have hlo_ge : 32768 ≤ lo:=testBit_15 hi lo hlo_lt hb0
    have hlane0 : p % B16 ≤ m % B16:=by dsimp only [lo,B16] at hlo_ge hp0 hm0 ⊢;omega
    have hbits' : ∀ i < k, ((m / B16+gMask k) - p / B16).testBit (16*i+15)=true:=by
      intro i hi_lt
      have hb:=hbits (i+1) (by omega)
      have h16 : 16*(i+1)+15=16+(16*i+15):=by omega
      rw [hd_eq,h16,← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow] at hb
      have hdiv : (65536*hi+lo) / 2 ^ 16=hi:=by omega
      rwa [hdiv] at hb
    have hih:=swar_lanes k hM hpd hmd hbits' v (j+1) hv
    simp only [qr]
    have hterm : ((p % B16 : Nat) : Int)*v j ≤ ((m % B16 : Nat) : Int)*v j:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlane0) (hv j)
    exact add_le_add hterm hih
structure ze where
  dm : Nat
  dx : Nat
  zp : Nat
def qT : qE:=fun _=>0
def uIM : Nat:=0x100010001000100010001000100010001
def K5M : Nat:=0x1000200020002000200020002000200020002
def yEM : Nat → Nat
  | 1=>0x100010001000100010001000100010001
  | 2=>0x100010001000100010001000100010000
  | 3=>0x100010001000100010001000100000000
  | 4=>0x100010001000100010001000000000000
  | 5=>0x100010001000100010000000000000000
  | 6=>0x100010001000100000000000000000000
  | 7=>0x100010001000000000000000000000000
  | 8=>0x100010000000000000000000000000000
  | 9=>0x100000000000000000000000000000000
  | _=>0
def vpM : Nat → Nat
  | 0=>0x100000000000000000000000000000000
  | 1=>0x100010000000000000000000000000001
  | 2=>0x100010001000000000000000000010001
  | 3=>0x100010001000100000000000100010001
  | 4=>0x100010001000100010001000100010001
  | 5=>0x100010001000100020002000100010001
  | 6=>0x100010001000200020002000200010001
  | 7=>0x100010002000200020002000200020001
  | 8=>0x100020002000200020002000200020002
  | _=>0
def vc (t d : Nat) : Aff:=⟨1<<<(160*t+16*d),0⟩
def vz (t:Nat) : Aff:=⟨1<<<(160*t+160),0⟩
def uI (t:Nat) : Aff:=⟨uIM<<<(160*t+16),0⟩
def k5 (t:Nat) : Aff:=⟨K5M<<<(160*t+16),0⟩
def yE (tn k : Nat) : Aff:=⟨yEM k<<<(160*tn+16),0⟩
def vp (t a : Nat) : Aff:=⟨vpM a<<<(160*t+16),0⟩
def yu (t dm dx a : Nat) : Aff :=
  let p:=vpM a<<<(160*t+16)
  let c1:=if Nat.beq dm (a+1) then 1 else 0
  let c2:=if Nat.beq dx (9 - a) then 1 else 0
  if Nat.beq c1 c2 then ⟨p,0⟩
  else if Nat.beq c1 1 then ⟨p+1,0⟩
  else ⟨p,1⟩
def y8 (t dm dx u : Nat) : Aff :=
  let p:=(vpM (9 - u)+(1<<<144))<<<(160*t+16)
  let c1:=if Nat.beq dm u then 1 else 0
  let c2:=if Nat.beq dx (10 - u) then 1 else 0
  if Nat.beq c1 c2 then ⟨p,0⟩
  else if Nat.beq c2 1 then ⟨p+1,0⟩
  else ⟨p,1⟩
private lemma sh_add (a b s : Nat) : (a+b)<<<s=(a<<<s)+(b<<<s):=by
  simp only [Nat.shiftLeft_eq];ring
private lemma sh_mul2 (a s : Nat) : (2*a)<<<s=2*(a<<<s):=by
  simp only [Nat.shiftLeft_eq];ring
private lemma sh_one (a s : Nat) : (1<<<a)<<<s=1<<<(s+a):=by
  simp only [Nat.shiftLeft_eq,one_mul,pow_add];ring
private lemma sh_lane (t d : Nat) : (1<<<(16*d))<<<(160*t+16)=(vc t (d+1)).p:=by
  unfold vc;rw [sh_one,show 160*t+16+16*d=160*t+16*(d+1) by omega]
private lemma sh_lane9 (t : Nat) : (1<<<144)<<<(160*t+16)=(vz t).p:=by
  unfold vz;rw [sh_one,show 160*t+16+144=160*t+160 by omega]
private lemma vc_m (t d : Nat) : (vc t d).m=0:=rfl
private lemma vz_m (t : Nat) : (vz t).m=0:=rfl
private lemma vc_eq (t d : Nat) (hd : 1 ≤ d) : vc t d=gE (10*t+d - 1):=by
  unfold vc gE;rw [show 160*t+16*d=16*(10*t+d - 1+1) by omega]
private lemma vz_eq (t : Nat) : vz t=gE (10*t+9):=by
  unfold vz gE;rw [show 160*t+160=16*(10*t+9+1) by omega]
private lemma uI_eq (t : Nat) :
    uI t=zF (vc t 1) (zF (vc t 2) (zF (vc t 3) (zF (vc t 4)
      (zF (vc t 5) (zF (vc t 6) (zF (vc t 7) (zF (vc t 8) (vc t 9)))))))) := by
  have hm : uIM=1<<<(16*0)+(1<<<(16*1)+(1<<<(16*2)+(1<<<(16*3)+
      (1<<<(16*4)+(1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8)))))))) := by decide
  unfold uI zF
  simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
private lemma k5_eq (t : Nat) : k5 t=zF (vz t) (ko (uI t)):=by
  have hm : K5M=1<<<144+2*uIM:=by decide
  unfold k5 zF ko uI
  simp only [wz,hm,sh_add,sh_mul2,sh_lane9,vz_m,Nat.add_zero,Nat.mul_zero]
private lemma yu_eq (t dm dx a : Nat) :
    yu t dm dx a=zq (vp t a)
      ((if Nat.beq dm (a+1) then (1:Int) else 0) - (if Nat.beq dx (9 - a) then 1 else 0)):=by
  unfold yu vp zq zF y3
  by_cases h1 : Nat.beq dm (a+1)=true <;>
  by_cases h2 : Nat.beq dx (9 - a)=true <;>
  simp [h1,h2]
  exact ⟨rfl,rfl⟩
private lemma y8_eq (t dm dx u : Nat) :
    y8 t dm dx u=zq (zF (vp t (9 - u)) (vz t))
      (-(if Nat.beq dm u then (1:Int) else 0)+(if Nat.beq dx (10 - u) then 1 else 0)):=by
  have hp : (vpM (9 - u)+(1<<<144))<<<(160*t+16)=(vp t (9 - u)).p+(vz t).p:=by
    rw [sh_add,sh_lane9];rfl
  unfold y8 zq zF y3
  rw [hp]
  by_cases h1 : Nat.beq dm u=true <;>
  by_cases h2 : Nat.beq dx (10 - u)=true <;>
  simp [h1,h2,vp,vz]
  exact ⟨rfl,rfl⟩
def yO (n:Nat) (cs : List qE) (j:Nat) : Int :=
  let c:=cs.getD (j / 10) qT
  if hd : j % 10 < 9 then (c ⟨j % 10,hd⟩ : Int)
  else ((n - 2*qA c : Nat) : Int)
lemma uK (n:Nat) (cs : List qE) : ∀ j,0 ≤ yO n cs j:=by
  intro j;unfold yO;dsimp only;split_ifs <;> exact Nat.cast_nonneg _
lemma yg {c:Int} (hc : c.natAbs ≤ 32) : qI 32 (y3 c) :=
  (vy (fun _=>0) hc (by decide : 32 < B16)).1
lemma zx (v : Nat → Int) {c:Int} (hc : c.natAbs < B16) : qb v (y3 c)=c :=
  (vy v (le_refl _) hc).2
lemma qq (n:Nat) (cs : List qE) {t d : Nat} (ht : t < 5) (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    qI 1 (vc t d) ∧ qb (yO n cs) (vc t d)=((cs.getD t qT) ⟨d - 1,by omega⟩ : Int):=by
  obtain ⟨hb,he⟩:=kQ (yO n cs) (j:=10*t+d - 1) (by omega)
  rw [vc_eq t d hd1]
  refine ⟨hb,?_⟩
  rw [he];unfold yO
  have hdiv : (10*t+d - 1) / 10=t:=by omega
  have hmod : (10*t+d - 1) % 10=d - 1:=by omega
  dsimp only;simp only [hdiv,hmod];rw [dif_pos (by omega)]
lemma wC (n:Nat) (cs : List qE) {t:Nat} (ht : t < 5) :
    qI 1 (vz t) ∧ qb (yO n cs) (vz t)=((n - 2*qA (cs.getD t qT) : Nat) : Int):=by
  obtain ⟨hb,he⟩:=kQ (yO n cs) (j:=10*t+9) (by omega)
  rw [vz_eq t]
  refine ⟨hb,?_⟩
  rw [he];unfold yO
  have hdiv : (10*t+9) / 10=t:=by omega
  have hmod : (10*t+9) % 10=9:=by omega
  dsimp only;simp only [hdiv,hmod];rw [dif_neg (by omega)]
lemma ut (n:Nat) (cs : List qE) {t:Nat} (ht : t < 5) :
    qI 9 (uI t) ∧ qb (yO n cs) (uI t)=(qA (cs.getD t qT) : Int):=by
  set v:=yO n cs
  set c:=cs.getD t qT
  obtain ⟨b1,v1⟩:=qq n cs ht (d:=1) (by omega) (by omega)
  obtain ⟨b2,v2⟩:=qq n cs ht (d:=2) (by omega) (by omega)
  obtain ⟨b3,v3⟩:=qq n cs ht (d:=3) (by omega) (by omega)
  obtain ⟨b4,v4⟩:=qq n cs ht (d:=4) (by omega) (by omega)
  obtain ⟨b5,v5⟩:=qq n cs ht (d:=5) (by omega) (by omega)
  obtain ⟨b6,v6⟩:=qq n cs ht (d:=6) (by omega) (by omega)
  obtain ⟨b7,v7⟩:=qq n cs ht (d:=7) (by omega) (by omega)
  obtain ⟨b8,v8⟩:=qq n cs ht (d:=8) (by omega) (by omega)
  obtain ⟨b9,v9⟩:=qq n cs ht (d:=9) (by omega) (by omega)
  obtain ⟨s8,e8⟩:=qj v (by decide) b8 b9
  obtain ⟨s7,e7⟩:=qj v (by decide) b7 s8
  obtain ⟨s6,e6⟩:=qj v (by decide) b6 s7
  obtain ⟨s5,e5⟩:=qj v (by decide) b5 s6
  obtain ⟨s4,e4⟩:=qj v (by decide) b4 s5
  obtain ⟨s3,e3⟩:=qj v (by decide) b3 s4
  obtain ⟨s2,e2⟩:=qj v (by decide) b2 s3
  obtain ⟨s1,e1⟩:=qj v (by decide) b1 s2
  rw [uI_eq t]
  refine ⟨s1,?_⟩
  unfold qA
  rw [e1,e2,e3,e4,e5,e6,e7,e8,v1,v2,v3,v4,v5,v6,v7,v8,v9]
  dsimp [c];omega
lemma uq {n:Nat} {cs : List qE} {t:Nat} (ht : t < 5)
    (h2n : 2*qA (cs.getD t qT) ≤ n) :
    qI 32 (k5 t) ∧ qb (yO n cs) (k5 t)=(n:Int):=by
  set v:=yO n cs
  obtain ⟨bz,ez⟩:=wC n cs ht
  obtain ⟨bL,eL⟩:=ut n cs ht
  obtain ⟨b2L,e2L⟩:=kf v (by decide) bL
  obtain ⟨bm,em⟩:=qj v (by decide) bz b2L
  rw [k5_eq t]
  refine ⟨qC (by omega) bm,?_⟩
  rw [em,ez,e2L,eL]
  generalize qA (cs.getD t qT)=vs at h2n ⊢
  omega
lemma wR (n:Nat) (cs : List qE) {tn:Nat} (htn : tn < 5)
    {k:Nat} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    qI 32 (yE tn k) ∧ qb (yO n cs) (yE tn k)=(ym (cs.getD tn qT) k : Int):=by
  set v:=yO n cs
  set c:=cs.getD tn qT
  obtain ⟨b1,v1⟩:=qq n cs htn (d:=1) (by omega) (by omega)
  obtain ⟨b2,v2⟩:=qq n cs htn (d:=2) (by omega) (by omega)
  obtain ⟨b3,v3⟩:=qq n cs htn (d:=3) (by omega) (by omega)
  obtain ⟨b4,v4⟩:=qq n cs htn (d:=4) (by omega) (by omega)
  obtain ⟨b5,v5⟩:=qq n cs htn (d:=5) (by omega) (by omega)
  obtain ⟨b6,v6⟩:=qq n cs htn (d:=6) (by omega) (by omega)
  obtain ⟨b7,v7⟩:=qq n cs htn (d:=7) (by omega) (by omega)
  obtain ⟨b8,v8⟩:=qq n cs htn (d:=8) (by omega) (by omega)
  obtain ⟨b9,v9⟩:=qq n cs htn (d:=9) (by omega) (by omega)
  obtain ⟨s8,e8⟩:=qj v (by decide) b8 b9
  obtain ⟨s7,e7⟩:=qj v (by decide) b7 s8
  obtain ⟨s6,e6⟩:=qj v (by decide) b6 s7
  obtain ⟨s5,e5⟩:=qj v (by decide) b5 s6
  obtain ⟨s4,e4⟩:=qj v (by decide) b4 s5
  obtain ⟨s3,e3⟩:=qj v (by decide) b3 s4
  obtain ⟨s2,e2⟩:=qj v (by decide) b2 s3
  obtain ⟨s1,e1⟩:=qj v (by decide) b1 s2
  interval_cases k
  · have hm : yEM 1=1<<<(16*0)+(1<<<(16*1)+(1<<<(16*2)+(1<<<(16*3)+(1<<<(16*4)+(1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8)))))))) := by decide
    have heq : yE tn 1=zF (vc tn 1) (zF (vc tn 2) (zF (vc tn 3) (zF (vc tn 4) (zF (vc tn 5) (zF (vc tn 6) (zF (vc tn 7) (zF (vc tn 8) (vc tn 9)))))))) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s1,by simp only [ym,v,c];rw [e1,e2,e3,e4,e5,e6,e7,e8,v1,v2,v3,v4,v5,v6,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 2=1<<<(16*1)+(1<<<(16*2)+(1<<<(16*3)+(1<<<(16*4)+(1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8))))))) := by decide
    have heq : yE tn 2=zF (vc tn 2) (zF (vc tn 3) (zF (vc tn 4) (zF (vc tn 5) (zF (vc tn 6) (zF (vc tn 7) (zF (vc tn 8) (vc tn 9))))))) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s2,by simp only [ym,v,c];rw [e2,e3,e4,e5,e6,e7,e8,v2,v3,v4,v5,v6,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 3=1<<<(16*2)+(1<<<(16*3)+(1<<<(16*4)+(1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8)))))) := by decide
    have heq : yE tn 3=zF (vc tn 3) (zF (vc tn 4) (zF (vc tn 5) (zF (vc tn 6) (zF (vc tn 7) (zF (vc tn 8) (vc tn 9)))))) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s3,by simp only [ym,v,c];rw [e3,e4,e5,e6,e7,e8,v3,v4,v5,v6,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 4=1<<<(16*3)+(1<<<(16*4)+(1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8))))) := by decide
    have heq : yE tn 4=zF (vc tn 4) (zF (vc tn 5) (zF (vc tn 6) (zF (vc tn 7) (zF (vc tn 8) (vc tn 9))))) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s4,by simp only [ym,v,c];rw [e4,e5,e6,e7,e8,v4,v5,v6,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 5=1<<<(16*4)+(1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8)))) := by decide
    have heq : yE tn 5=zF (vc tn 5) (zF (vc tn 6) (zF (vc tn 7) (zF (vc tn 8) (vc tn 9)))) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s5,by simp only [ym,v,c];rw [e5,e6,e7,e8,v5,v6,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 6=1<<<(16*5)+(1<<<(16*6)+(1<<<(16*7)+1<<<(16*8))) := by decide
    have heq : yE tn 6=zF (vc tn 6) (zF (vc tn 7) (zF (vc tn 8) (vc tn 9))) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s6,by simp only [ym,v,c];rw [e6,e7,e8,v6,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 7=1<<<(16*6)+(1<<<(16*7)+1<<<(16*8)) := by decide
    have heq : yE tn 7=zF (vc tn 7) (zF (vc tn 8) (vc tn 9)) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s7,by simp only [ym,v,c];rw [e7,e8,v7,v8,v9];dsimp;omega⟩
  · have hm : yEM 8=1<<<(16*7)+1<<<(16*8) := by decide
    have heq : yE tn 8=zF (vc tn 8) (vc tn 9) := by
      unfold yE zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s8,by simp only [ym,v,c];rw [e8,v8,v9];dsimp;try omega⟩
  · have hm : yEM 9=1<<<(16*8) := by decide
    have heq : yE tn 9=vc tn 9 := by
      unfold yE;rw [hm,sh_lane];rfl
    rw [heq];exact ⟨qC (by omega) b9,by simp only [ym,v,c];rw [v9];rfl⟩
lemma ul (n:Nat) (cs : List qE) {t:Nat} (ht : t < 5) {a:Nat} (ha : a ≤ 8) :
    let c:=cs.getD t qT
    qI 17 (vp t a) ∧
    qb (yO n cs) (vp t a)=(yZ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) a : Int):=by
  set v:=yO n cs
  set c:=cs.getD t qT
  obtain ⟨b1,v1⟩:=qq n cs ht (d:=1) (by omega) (by omega)
  obtain ⟨b2,v2⟩:=qq n cs ht (d:=2) (by omega) (by omega)
  obtain ⟨b3,v3⟩:=qq n cs ht (d:=3) (by omega) (by omega)
  obtain ⟨b4,v4⟩:=qq n cs ht (d:=4) (by omega) (by omega)
  obtain ⟨b5,v5⟩:=qq n cs ht (d:=5) (by omega) (by omega)
  obtain ⟨b6,v6⟩:=qq n cs ht (d:=6) (by omega) (by omega)
  obtain ⟨b7,v7⟩:=qq n cs ht (d:=7) (by omega) (by omega)
  obtain ⟨b8,v8⟩:=qq n cs ht (d:=8) (by omega) (by omega)
  obtain ⟨b9,v9⟩:=qq n cs ht (d:=9) (by omega) (by omega)
  obtain ⟨bL,vL⟩:=ut n cs ht
  obtain ⟨p18,e18⟩:=qj v (by decide) b1 b8
  obtain ⟨p27,e27⟩:=qj v (by decide) b2 b7
  obtain ⟨p36,e36⟩:=qj v (by decide) b3 b6
  obtain ⟨p45,e45⟩:=qj v (by decide) b4 b5
  obtain ⟨s1,es1⟩:=qj v (by decide) b9 p18
  obtain ⟨s2,es2⟩:=qj v (by decide) s1 p27
  obtain ⟨s3,es3⟩:=qj v (by decide) s2 p36
  obtain ⟨s5,es5⟩:=qj v (by decide) bL p45
  obtain ⟨s6,es6⟩:=qj v (by decide) s5 p36
  obtain ⟨s7,es7⟩:=qj v (by decide) s6 p27
  obtain ⟨s8,es8⟩:=qj v (by decide) s7 p18
  dsimp only
  interval_cases a
  · have hm : vpM 0=1<<<(16*8):=by decide
    have heq : vp t 0=vc t 9:=by unfold vp;rw [hm,sh_lane];rfl
    rw [heq];exact ⟨qC (by omega) b9,by simp only [yZ,v,c];rw [v9];rfl⟩
  · have hm : vpM 1=1<<<(16*8)+(1<<<(16*0)+1<<<(16*7)):=by decide
    have heq : vp t 1=zF (vc t 9) (zF (vc t 1) (vc t 8)):=by
      unfold vp zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s1,by simp only [yZ,v,c];rw [es1,e18,v9,v1,v8];dsimp;omega⟩
  · have hm : vpM 2=(1<<<(16*8)+(1<<<(16*0)+1<<<(16*7)))+(1<<<(16*1)+1<<<(16*6)):=by decide
    have heq : vp t 2=zF (zF (vc t 9) (zF (vc t 1) (vc t 8))) (zF (vc t 2) (vc t 7)):=by
      unfold vp zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s2,by simp only [yZ,v,c];rw [es2,es1,e18,e27,v9,v1,v8,v2,v7];dsimp;omega⟩
  · have hm : vpM 3=((1<<<(16*8)+(1<<<(16*0)+1<<<(16*7)))+(1<<<(16*1)+1<<<(16*6)))+(1<<<(16*2)+1<<<(16*5)):=by decide
    have heq : vp t 3=zF (zF (zF (vc t 9) (zF (vc t 1) (vc t 8))) (zF (vc t 2) (vc t 7))) (zF (vc t 3) (vc t 6)):=by
      unfold vp zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s3,by simp only [yZ,v,c];rw [es3,es2,es1,e18,e27,e36,v9,v1,v8,v2,v7,v3,v6];dsimp;omega⟩
  · have hm : vpM 4=uIM:=by decide
    have heq : vp t 4=uI t:=by unfold vp uI;rw [hm]
    rw [heq];exact ⟨qC (by omega) bL,by simp only [yZ,qA,v,c] at vL ⊢;exact vL⟩
  · have hm : vpM 5=uIM+(1<<<(16*3)+1<<<(16*4)):=by decide
    have heq : vp t 5=zF (uI t) (zF (vc t 4) (vc t 5)):=by
      unfold vp uI zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s5,by simp only [yZ,qA,v,c] at vL ⊢;rw [es5,e45,vL,v4,v5];dsimp;omega⟩
  · have hm : vpM 6=(uIM+(1<<<(16*3)+1<<<(16*4)))+(1<<<(16*2)+1<<<(16*5)):=by decide
    have heq : vp t 6=zF (zF (uI t) (zF (vc t 4) (vc t 5))) (zF (vc t 3) (vc t 6)):=by
      unfold vp uI zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s6,by simp only [yZ,qA,v,c] at vL ⊢;rw [es6,es5,e45,e36,vL,v4,v5,v3,v6];dsimp;omega⟩
  · have hm : vpM 7=((uIM+(1<<<(16*3)+1<<<(16*4)))+(1<<<(16*2)+1<<<(16*5)))+(1<<<(16*1)+1<<<(16*6)):=by decide
    have heq : vp t 7=zF (zF (zF (uI t) (zF (vc t 4) (vc t 5))) (zF (vc t 3) (vc t 6))) (zF (vc t 2) (vc t 7)):=by
      unfold vp uI zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s7,by simp only [yZ,qA,v,c] at vL ⊢;rw [es7,es6,es5,e45,e36,e27,vL,v4,v5,v3,v6,v2,v7];dsimp;omega⟩
  · have hm : vpM 8=(((uIM+(1<<<(16*3)+1<<<(16*4)))+(1<<<(16*2)+1<<<(16*5)))+(1<<<(16*1)+1<<<(16*6)))+(1<<<(16*0)+1<<<(16*7)):=by decide
    have heq : vp t 8=zF (zF (zF (zF (uI t) (zF (vc t 4) (vc t 5))) (zF (vc t 3) (vc t 6))) (zF (vc t 2) (vc t 7))) (zF (vc t 1) (vc t 8)):=by
      unfold vp uI zF;simp only [wz,hm,sh_add,sh_lane,vc_m,Nat.add_zero]
    rw [heq];exact ⟨qC (by omega) s8,by simp only [yZ,qA,v,c] at vL ⊢;rw [es8,es7,es6,es5,e45,e36,e27,e18,vL,v4,v5,v3,v6,v2,v7,v1,v8];dsimp;omega⟩
lemma wu {n:Nat} {cs : List qE} {t dm dx a : Nat} (ht : t < 5)
    (hv : qO n (cs.getD t qT))
    (hdm : qf (cs.getD t qT)=dm) (hdx : qV (cs.getD t qT)=dx) (ha : a ≤ 8) :
    qI 20 (yu t dm dx a) ∧
    qb (yO n cs) (yu t dm dx a)=(qd (cs.getD t qT) a : Int):=by
  obtain ⟨bs,es⟩:=ul n cs ht ha
  set k : Int:=(if Nat.beq dm (a+1) then (1:Int) else 0) - (if Nat.beq dx (9 - a) then 1 else 0)
  have hk_abs : k.natAbs ≤ 2:=by
    dsimp [k];split_ifs <;> decide
  obtain ⟨ba,ea⟩:=zc (yO n cs) (M:=17) (K:=2) (by decide) hk_abs bs
  rw [yu_eq]
  refine ⟨qC (by omega) ba,?_⟩
  rw [ea,es]
  have hk_eq : k=(if qf (cs.getD t qT)=a+1 then (1:Int) else 0) -
      (if qV (cs.getD t qT)=9 - a then 1 else 0):=by
    dsimp [k];simp only [Nat.beq_eq,hdm,hdx]
  rw [hk_eq,(zm hv).1 a ha]
  ring
lemma wM {n:Nat} {cs : List qE} {t dm dx u : Nat} (ht : t < 5)
    (hv : qO n (cs.getD t qT))
    (hdm : qf (cs.getD t qT)=dm) (hdx : qV (cs.getD t qT)=dx)
    (hu1 : 1 ≤ u) (hu9 : u ≤ 9) :
    qI 20 (y8 t dm dx u) ∧
    qb (yO n cs) (y8 t dm dx u)=(qU n (cs.getD t qT) u : Int):=by
  obtain ⟨bs,es⟩:=ul n cs ht (a:=9 - u) (by omega)
  obtain ⟨bz,ez⟩:=wC n cs ht
  obtain ⟨bsz,esz⟩:=qj (yO n cs) (by decide) bs bz
  set k : Int:=-(if Nat.beq dm u then (1:Int) else 0)+(if Nat.beq dx (10 - u) then 1 else 0)
  have hk_abs : k.natAbs ≤ 2:=by
    dsimp [k];split_ifs <;> decide
  obtain ⟨bb,eb⟩:=zc (yO n cs) (M:=18) (K:=2) (by decide) hk_abs bsz
  rw [y8_eq]
  refine ⟨bb,?_⟩
  rw [eb,esz,es,ez]
  have hk_eq : k = -(if qf (cs.getD t qT)=u then (1:Int) else 0) +
      (if qV (cs.getD t qT)=10 - u then 1 else 0):=by
    dsimp [k];simp only [Nat.beq_eq,hdm,hdx]
  rw [hk_eq,vQ hv hu1 hu9]
  ring
def getBaseAff (cyc:Bool) (zmode:Nat) (st : List ze) (cid:Nat) : Aff :=
  let ln:=st.length
  if Nat.blt cid 8 then
    let t:=1+(cid>>>1)
    if Nat.blt t ln then
      if Nat.beq (cid&&&1) 0 then yj (k5 t) (k5 0) else yj (k5 0) (k5 t)
    else ⟨0,0⟩
  else if Nat.blt cid 16 then
    let sub:=cid - 8
    if Nat.beq zmode 1 then
      if Nat.beq sub 0 then
        if Nat.blt 1 ln then yj (zqP (vz 0) 2) (vz 1) else ⟨0,0⟩
      else
        let t:=sub+1
        if Nat.blt t ln then yj (vz 0) (vz t) else ⟨0,0⟩
    else if Nat.beq zmode 2 then
      let t:=1+(sub>>>1)
      if Nat.blt t ln then
        if Nat.beq (sub&&&1) 0 then yj (vz t) (vz 0) else yj (vz 0) (vz t)
      else ⟨0,0⟩
    else ⟨0,0⟩
  else if Nat.blt cid 76 then
    let rel:=cid - 16
    let t:=rel / 12
    let sub:=rel % 12
    if Nat.blt t ln then
      let s:=st.getD t ⟨1,1,0⟩
      let dm:=s.dm;let dx:=s.dx;let zp:=s.zp
      if Nat.beq sub 0 then
        if Nat.beq zp 0 then yj (vz t) ⟨0,0⟩
        else if Nat.beq zp 1 then yj ⟨1,0⟩ (vz t)
        else if Nat.beq zp 2 then yj ⟨2,0⟩ (vz t)
        else ⟨0,0⟩
      else if Nat.ble sub 9 then
        if Nat.blt sub dm||Nat.blt dx sub then yj (vc t sub) ⟨0,0⟩ else ⟨0,0⟩
      else if Nat.beq sub 10 then
        if Nat.beq dm 1&&Nat.beq dx 1 then yj ⟨2,0⟩ (vc t 1) else yj ⟨1,0⟩ (vc t dm)
      else
        if !(Nat.beq dm 1&&Nat.beq dx 1)&&Nat.blt dm dx then yj ⟨1,0⟩ (vc t dx) else ⟨0,0⟩
    else ⟨0,0⟩
  else if Nat.blt cid 301 then
    let rel:=cid - 76
    let t:=rel / 45
    let sub:=rel % 45
    let steps:=if cyc then ln else ln - 1
    if Nat.blt t steps then
      let tn:=(t+1) % ln
      let s:=st.getD t ⟨1,1,0⟩
      let dm:=s.dm;let dx:=s.dx;let zp:=s.zp
      let dx1:=(st.getD tn ⟨1,1,0⟩).dx
      if Nat.blt sub 36 then
        let k:=(sub>>>2)+1
        let r:=sub&&&3
        let Gk:=yE tn k
        if Nat.beq r 0 then yj Gk (y8 t dm dx k)
        else if Nat.beq r 1 then yj Gk (yu t dm dx (9 - k))
        else if Nat.beq r 2 then
          let a0:=if Nat.ble (dm - 1) (9 - dx) then dm - 1 else 9 - dx
          if Nat.ble a0 (9 - k) then yj Gk (y8 t dm dx (a0+k)) else ⟨0,0⟩
        else
          if Nat.ble 1 zp&&Nat.blt dx1 k then yj (yu t dm dx (9 - k)) ⟨0,0⟩ else ⟨0,0⟩
      else
        let u:=sub - 36
        let a:=u>>>1
        let r:=u&&&1
        let diffPos:=zp+(if Nat.beq dx (a+1) then 1 else 0)+(if Nat.beq dx (9 - a) then 1 else 0)
        let diffNeg:=(if Nat.beq dm (9 - a) then 1 else 0)+(if Nat.beq dm (a+1) then 1 else 0)
        if Nat.beq r 0 then
          if Nat.ble diffNeg diffPos then yj (yu t dm dx a) (yE tn (9 - 2*a))
          else if Nat.beq zp 0 then yj (y8 t dm dx (9 - a)) (yE tn (9 - 2*a))
          else yj (zqM (yu t dm dx a) (diffNeg - diffPos)) (yE tn (9 - 2*a))
        else
          if Nat.blt a 4 then
            if Nat.ble diffNeg diffPos then yj (yE tn (8 - 2*a)) (y8 t dm dx (9 - a))
            else if Nat.beq zp 0 then yj (yE tn (8 - 2*a)) (yu t dm dx a)
            else yj (yE tn (8 - 2*a)) (zqP (y8 t dm dx (9 - a)) (diffNeg - diffPos))
          else ⟨0,0⟩
    else ⟨0,0⟩
  else ⟨0,0⟩
def listGetAff : List Aff → Nat → Aff
  | [],_=>⟨0,0⟩
  | e :: _,0=>e
  | _ :: es,k+1=>listGetAff es k
def getAff (cyc:Bool) (zmode:Nat) (st : List ze) (brRev : List Aff) (brLen cid : Nat) : Aff :=
  if Nat.blt cid 301 then getBaseAff cyc zmode st cid
  else
    let bidx:=cid - 301
    if Nat.blt bidx brLen then listGetAff brRev (brLen - 1 - bidx) else ⟨0,0⟩
def pushBr (brRev : List Aff) (brLen : Nat) : List Aff → List Aff × Nat
  | []=>(brRev,brLen)
  | e :: es=>pushBr (e :: brRev) (brLen+1) es
def zV (cyc:Bool) (zmode:Nat) (st : List ze) (brRev : List Aff) (brLen : Nat) :
    List (Nat × Nat) → Nat × Nat × Nat
  | []=>(0,0,0)
  | (cid,w) :: ws =>
    let (wSum,pSum,mSum):=zV cyc zmode st brRev brLen ws
    match getAff cyc zmode st brRev brLen cid with
    | ⟨ep,em⟩ =>
      let ws2:=wSum+w
      let ps2:=pSum+w*ep
      let ms2:=mSum+w*em
      if Nat.beq ws2 0 then
        if Nat.beq ps2 0 then (0,0,ms2) else (0,ps2,ms2)
      else
        if Nat.beq ps2 0 then
          if Nat.beq ms2 0 then (ws2,0,0) else (ws2,0,ms2)
        else
          if Nat.beq ms2 0 then (ws2,ps2,0) else (ws2,ps2,ms2)
private lemma kB (a b c : Nat) :
    (if Nat.beq a 0 then
      if Nat.beq b 0 then (0,0,c) else (0,b,c)
    else
      if Nat.beq b 0 then
        if Nat.beq c 0 then (a,0,0) else (a,0,c)
      else
        if Nat.beq c 0 then (a,b,0) else (a,b,c))=(a,b,c):=by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;> simp [ha,hb,hc]
def wl (cyc:Bool) (zmode:Nat) (st : List ze) (brRev : List Aff) (brLen : Nat)
    (ws : List (Nat × Nat)) : Bool :=
  let (wSum,pSum,mSum):=zV cyc zmode st brRev brLen ws
  Nat.blt wSum 512 &&
    Nat.beq (((mSum+G51) - (pSum+1))&&&G51) G51
def baseOk (v : Nat → Int) (cyc:Bool) (zmode:Nat) (st : List ze) : Prop :=
  ∀ cid,qI 64 (getBaseAff cyc zmode st cid) ∧ 0 ≤ qb v (getBaseAff cyc zmode st cid)
def qv (v : Nat → Int) (brRev : List Aff) : Prop :=
  ∀ e ∈ brRev,qI 64 e ∧ 0 ≤ qb v e
def y5 (v : Nat → Int) (bs : List Aff) : Prop :=
  ∀ e ∈ bs,qI 64 e ∧ 0 ≤ qb v e
lemma zv (v : Nat → Int) : y5 v []:=by
  intro _ h;cases h
lemma qX {v : Nat → Int} {l r : Aff} {es : List Aff}
    (hl : qI 32 l) (hr : qI 32 r) (hle : qb v l ≤ qb v r)
    (hes : y5 v es) : y5 v (yj l r :: es):=by
  intro e he
  rcases List.mem_cons.1 he with rfl | hrest
  · exact uP hl hr hle
  · exact hes e hrest
private lemma listGetAff_sound {v : Nat → Int} :
    ∀ {es : List Aff} (k:Nat),qv v es →
      qI 64 (listGetAff es k) ∧ 0 ≤ qb v (listGetAff es k)
  | [],_,_=>⟨⟨zG 51 64,zG 51 64⟩,by simp [listGetAff,qb]⟩
  | e :: _,0,hes=>hes e List.mem_cons_self
  | e :: es,k+1,hes=>listGetAff_sound k (fun x hx=>hes x (List.mem_cons_of_mem e hx))
private lemma getAff_sound {v : Nat → Int} {cyc:Bool} {zmode:Nat} {st : List ze}
    {brRev : List Aff} {brLen : Nat}
    (hbase : baseOk v cyc zmode st) (hbr : qv v brRev) (cid:Nat) :
    qI 64 (getAff cyc zmode st brRev brLen cid) ∧
    0 ≤ qb v (getAff cyc zmode st brRev brLen cid):=by
  unfold getAff
  by_cases h1 : Nat.blt cid 301=true
  · rw [if_pos h1];exact hbase cid
  · rw [if_neg h1];dsimp only
    by_cases h2 : Nat.blt (cid - 301) brLen=true
    · rw [if_pos h2];exact listGetAff_sound _ hbr
    · rw [if_neg h2];exact ⟨⟨zG 51 64,zG 51 64⟩,by simp [qb]⟩
lemma pushBr_sound {v : Nat → Int} :
    ∀ {brRev bs : List Aff} {brLen : Nat},
      qv v brRev → y5 v bs → qv v (pushBr brRev brLen bs).1
  | _,[],_,hbr,_=>hbr
  | brRev,e :: es,brLen,hbr,hbs=>by
    dsimp only [pushBr]
    apply pushBr_sound
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hrest
      · exact hbs _ List.mem_cons_self
      · exact hbr x hrest
    · exact fun x hx=>hbs x (List.mem_cons_of_mem e hx)
private lemma vM {v : Nat → Int} {cyc:Bool} {zmode:Nat} {st : List ze}
    {brRev : List Aff} {brLen : Nat}
    (hbase : baseOk v cyc zmode st) (hbr : qv v brRev) :
    ∀ (ws : List (Nat × Nat)),
      (zV cyc zmode st brRev brLen ws).1 < 512 →
      let (wSum,pSum,mSum):=zV cyc zmode st brRev brLen ws
      qp 51 (64*wSum) pSum ∧
      qp 51 (64*wSum) mSum ∧
      0 ≤ qh v pSum - qh v mSum
  | [],_=>⟨zG 51 0,zG 51 0,by simp⟩
  | (cid,w) :: ws,hlt=>by
    have he:=getAff_sound (brLen:=brLen) hbase hbr cid
    set e:=getAff cyc zmode st brRev brLen cid
    have hcomb_eq : zV cyc zmode st brRev brLen ((cid,w) :: ws) =
        ((zV cyc zmode st brRev brLen ws).1+w,
         (zV cyc zmode st brRev brLen ws).2.1+w*e.p,
         (zV cyc zmode st brRev brLen ws).2.2+w*e.m):=by
      conv_lhs=>unfold zV
      rcases zV cyc zmode st brRev brLen ws with ⟨ws0,ps0,ms0⟩
      dsimp only [e]
      rcases getAff cyc zmode st brRev brLen cid with ⟨ep,em⟩
      exact kB _ _ _
    rw [hcomb_eq] at hlt ⊢
    dsimp only at hlt ⊢
    set wSum:=(zV cyc zmode st brRev brLen ws).1
    set pSum:=(zV cyc zmode st brRev brLen ws).2.1
    set mSum:=(zV cyc zmode st brRev brLen ws).2.2
    have hw_lt : wSum < 512:=by omega
    obtain ⟨hbp,hbm,hnn⟩:=vM hbase hbr ws hw_lt
    have hw64 : w*64 < B16:=by unfold B16;omega
    have hsum64 : 64*wSum+w*64 < B16:=by unfold B16;omega
    have hwp:=y1 hw64 he.1.1
    have hwm:=y1 hw64 he.1.2
    have hbp2:=yH hsum64 hbp hwp
    have hbm2:=yH hsum64 hbm hwm
    have heq64 : 64*wSum+w*64=64*(wSum+w):=by ring
    rw [heq64] at hbp2 hbm2
    refine ⟨hbp2,hbm2,?_⟩
    rw [yG v hsum64 hbp hwp,yG v hsum64 hbm hwm,
        y2 v hw64 he.1.1,y2 v hw64 he.1.2]
    have hw_ev : 0 ≤ (w:Int)*(qh v e.p - qh v e.m) :=
      mul_nonneg (Nat.cast_nonneg w) he.2
    linarith
lemma vS {v : Nat → Int} {cyc:Bool} {zmode:Nat} {st : List ze}
    {brRev : List Aff} {brLen : Nat} {ws : List (Nat × Nat)}
    (hv : ∀ j,0 ≤ v j) (hbase : baseOk v cyc zmode st) (hbr : qv v brRev)
    (hok : wl cyc zmode st brRev brLen ws=true) : False:=by
  unfold wl at hok
  rcases hcomb : zV cyc zmode st brRev brLen ws with ⟨wSum,pSum,mSum⟩
  rw [hcomb] at hok
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hok
  obtain ⟨hw,hsw⟩:=hok
  have hw' : (zV cyc zmode st brRev brLen ws).1 < 512:=by rw [hcomb];exact hw
  have hprops:=vM hbase hbr ws hw'
  rw [hcomb] at hprops
  obtain ⟨hbp,hbm,hnn⟩:=hprops
  set M:=64*wSum+1
  have hM : M < 32768:=by omega
  have hp_dm:=Nat.div_add_mod pSum B16
  have hp_mod : (pSum+1) % B16=pSum % B16+1:=by
    have:=hbp.1;unfold B16 at *;omega
  have hp_div : (pSum+1) / B16=pSum / B16:=by
    have:=hbp.1;unfold B16 at *;omega
  have hbp1 : qp 51 M (pSum+1):=⟨by rw [hp_mod];have:=hbp.1;omega,by rw [hp_div];exact vO (by omega) hbp.2⟩
  have hbm1 : qp 51 M mSum:=vO (by omega) hbm
  rw [g51_eq] at hsw
  have hbits : ∀ i < 51,((mSum+gMask 51) - (pSum+1)).testBit (16*i+15)=true:=by
    intro i hi
    have hgb:=gMask_bit 51 i hi
    have htb:=congrArg (fun x=>x.testBit (16*i+15)) hsw
    rw [Nat.testBit_and,hgb,Bool.and_true] at htb
    exact htb
  set v' : Nat → Int:=fun t=>match t with | 0=>1 | t'+1=>v t'
  have hv' : ∀ t,0 ≤ v' t:=by
    intro t;cases t with | zero=>norm_num | succ j=>exact hv j
  have hle:=swar_lanes 51 hM hbp1 hbm1 hbits v' 0 hv'
  have hqr_p : qr v' 51 0 (pSum+1)=qh v pSum+1:=by
    simp only [qr,v',hp_mod,hp_div,qh]
    push_cast;ring
  have hqr_m : qr v' 51 0 mSum=qh v mSum:=by
    simp only [qr,v',qh]
    ring
  rw [hqr_p,hqr_m] at hle
  linarith
def jc (len t dm dx k a : Nat) : List (List Aff) :=
  let tn:=(t+1) % len
  let Gk:=yE tn k
  if Nat.beq k 9 then
    [ [yj (y8 t dm dx 9) (yu t dm dx 0),
       yj Gk (y8 t dm dx 9),yj (y8 t dm dx 9) Gk],
      [yj (zqP (yu t dm dx 0) 1) (y8 t dm dx 9),
       yj Gk (yu t dm dx 0),yj (yu t dm dx 0) Gk] ]
  else
    let Aa:=yu t dm dx a
    let Aa1:=zqP Aa 1
    let Aap1:=yu t dm dx (a+1)
    let Aap1_1:=zqP Aap1 1
    let Bak:=y8 t dm dx (a+k)
    let Bap1k:=y8 t dm dx (a+1+k)
    [ [yj Bak Aa,yj Bak Gk],
      [yj Aap1_1 Bap1k,yj Aap1 Gk],
      [yj Aa1 Bak,yj Bap1k Aa,yj Gk Aa,yj Aa Gk],
      [yj Aa1 Bak,yj Aa1 Bap1k,yj Bap1k Aap1,yj Gk Bap1k,yj Bap1k Gk] ]
def vR : List (List Nat):=[
  [0,1,1,1,0,0,0,2,0],[0,1,0,1,0,1,1,1,0],
  [0,1,0,1,1,1,0,1,0],[1,1,0,1,0,1,0,1,0],
  [0,1,0,1,0,2,0,0,1],
  [0,1,1,1,1,0,0,2,0],[1,1,0,1,0,1,1,1,0],
  [0,1,0,1,1,2,0,0,1],[1,1,1,1,0,0,0,2,0],
  [0,1,0,1,0,2,1,0,1],
  [0,1,1,1,0,0,1,2,0],[0,1,0,1,1,1,1,1,0],
  [1,1,0,1,1,1,0,1,0],[1,1,0,1,0,2,0,0,1],
  [0,1,1,1,0,1,0,1,1],
  [1,1,1,1,0,0,1,2,0],[0,1,0,1,1,2,1,0,1],
  [1,1,1,1,1,0,0,2,0],[1,1,0,1,0,2,1,0,1],
  [0,1,1,1,1,1,0,1,1],
  [0,1,1,1,1,0,1,2,0],[1,1,0,1,1,1,1,1,0],
  [1,1,0,1,1,2,0,0,1],[1,1,1,1,0,1,0,1,1],
  [0,1,1,1,0,1,1,1,1],
  [1,1,1,1,1,0,1,2,0],[1,1,0,1,1,2,1,0,1],
  [1,1,1,1,1,1,0,1,1],[1,1,1,1,0,1,1,1,1],
  [0,1,1,1,1,1,1,1,1]]
def kC : List Nat:=[0,1,3,4,5,6,7,8]
def zl (row : List Nat) (i:Nat) : Aff :=
  let base:=⟨row.getD i 0,0⟩
  if Nat.beq i 1||Nat.beq i 3||Nat.beq i 5||Nat.beq i 7 then
    zF base (zqM (vz 0) 1)
  else base
def zw (arg:Nat) : List Aff :=
  let row:=vR.getD arg []
  yj (zqP (vc 0 3) 1) ⟨row.getD 2 0,0⟩ ::
    kC.foldr (fun i acc =>
      let tgt:=zl row i
      yj (zqP (vc 0 (i+1)) 1) tgt :: yj (zqP tgt 1) (vc 0 (i+1)) :: acc) []
structure yJ (n:Nat) (cyc:Bool) (zmode:Nat) (st : List ze) (cs : List qE) : Prop where
  hlen : cs.length=st.length
  hlen2 : 2 ≤ st.length
  hlen5 : st.length ≤ 5
  hvalid : ∀ t < st.length,qO n (cs.getD t qT)
  hdm : ∀ t < st.length,qf (cs.getD t qT)=(st.getD t ⟨1,1,0⟩).dm
  hdx : ∀ t < st.length,qV (cs.getD t qT)=(st.getD t ⟨1,1,0⟩).dx
  hzp_le : ∀ t < st.length,(st.getD t ⟨1,1,0⟩).zp ≤ 2
  hzp_lb : ∀ t < st.length,(st.getD t ⟨1,1,0⟩).zp ≤ n - 2*qA (cs.getD t qT)
  hzp_zero : ∀ t < st.length,(st.getD t ⟨1,1,0⟩).zp=0 → n - 2*qA (cs.getD t qT)=0
  hstep : ∀ t < (if cyc then st.length else st.length - 1),
    cs.getD ((t+1) % st.length) qT=qB n (cs.getD t qT)
  hzmode1 : zmode=1 →
    (n - 2*qA (cs.getD 0 qT))+2 ≤ n - 2*qA (cs.getD 1 qT) ∧
    ∀ t < st.length,n - 2*qA (cs.getD 0 qT) ≤ n - 2*qA (cs.getD t qT)
  hzmode2 : zmode=2 →
    ∀ t < st.length,n - 2*qA (cs.getD t qT)=n - 2*qA (cs.getD 0 qT)
private lemma jB {A B : Nat → Nat} {a:Nat} (ha : a ≤ 4)
    (hle : A a ≤ B (9 - a)) : A a ≤ qK A B (9 - 2*a):=by
  have hm:=qz A B (k:=9 - 2*a) (a:=a) (by omega) (by omega) (by omega)
  have heq : a+(9 - 2*a)=9 - a:=by omega
  rw [heq] at hm;omega
private lemma ye {A B : Nat → Nat}
    (hA : ∀ a₁ a₂,a₁ ≤ a₂ → a₂ ≤ 8 → A a₁ ≤ A a₂)
    (hB : ∀ u₁ u₂,1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 9 → B u₂ ≤ B u₁)
    {a C : Nat} (ha : a < 4) (haC : A a ≤ C) (hbC : B (9 - a) ≤ C) :
    qK A B (8 - 2*a) ≤ C:=by
  apply zI A B (by omega) (by omega)
  intro j hj
  by_cases hja : j ≤ a
  · exact le_trans (Nat.min_le_left _ _) (le_trans (hA j a hja (by omega)) haC)
  · exact le_trans (Nat.min_le_right _ _)
      (le_trans (hB (9 - a) (j+(8 - 2*a)) (by omega) (by omega) (by omega)) hbC)
lemma base_sound {n:Nat} {cyc:Bool} {zmode:Nat} {st : List ze} {cs : List qE}
    (htr : yJ n cyc zmode st cs) :
    baseOk (yO n cs) cyc zmode st:=by
  intro cid
  set v:=yO n cs
  have hlen2:=htr.hlen2
  have hlen5:=htr.hlen5
  have hzeroAff : qI 64 ⟨0,0⟩ ∧ 0 ≤ qb v ⟨0,0⟩:=⟨⟨zG 51 64,zG 51 64⟩,by simp [qb]⟩
  unfold getBaseAff
  dsimp only
  by_cases hc8 : Nat.blt cid 8=true
  · rw [if_pos hc8]
    set t:=1+(cid>>>1)
    by_cases ht : Nat.blt t st.length=true
    · rw [if_pos ht];rw [Nat.blt_eq] at ht
      obtain ⟨bm_t,em_t⟩:=uq (n:=n) (cs:=cs) (t:=t) (by omega) (htr.hvalid t ht).2.1
      obtain ⟨bm_0,em_0⟩:=uq (n:=n) (cs:=cs) (t:=0) (by omega) (htr.hvalid 0 (by omega)).2.1
      split_ifs
      · exact uP bm_t bm_0 (le_of_eq (em_t.trans em_0.symm))
      · exact uP bm_0 bm_t (le_of_eq (em_0.trans em_t.symm))
    · rw [if_neg ht];exact hzeroAff
  · rw [if_neg hc8]
    by_cases hc16 : Nat.blt cid 16=true
    · rw [if_pos hc16]
      set sub:=cid - 8
      by_cases hz1 : Nat.beq zmode 1=true
      · rw [if_pos hz1];rw [Nat.beq_eq] at hz1
        obtain ⟨h01,h0t⟩:=htr.hzmode1 hz1
        obtain ⟨bz0,ez0⟩:=wC n cs (t:=0) (by omega)
        by_cases hs0 : Nat.beq sub 0=true
        · rw [if_pos hs0]
          by_cases h1ln : Nat.blt 1 st.length=true
          · rw [if_pos h1ln]
            obtain ⟨bz1,ez1⟩:=wC n cs (t:=1) (by omega)
            obtain ⟨bz0_2,ez0_2⟩:=zc v (M:=1) (K:=2) (k:=2) (by decide) (by decide) bz0
            rw [zqP_2]
            apply uP (qC (by omega) bz0_2) (qC (by omega) bz1)
            rw [ez0_2,ez0,ez1];exact_mod_cast h01
          · rw [if_neg h1ln];exact hzeroAff
        · rw [if_neg hs0]
          set t:=sub+1
          by_cases ht : Nat.blt t st.length=true
          · rw [if_pos ht];rw [Nat.blt_eq] at ht
            obtain ⟨bzt,ezt⟩:=wC n cs (t:=t) (by omega)
            apply uP (qC (by omega) bz0) (qC (by omega) bzt)
            rw [ez0,ezt];exact_mod_cast h0t t ht
          · rw [if_neg ht];exact hzeroAff
      · rw [if_neg hz1]
        by_cases hz2 : Nat.beq zmode 2=true
        · rw [if_pos hz2];rw [Nat.beq_eq] at hz2
          have h0t:=htr.hzmode2 hz2
          obtain ⟨bz0,ez0⟩:=wC n cs (t:=0) (by omega)
          set t:=1+(sub>>>1)
          by_cases ht : Nat.blt t st.length=true
          · rw [if_pos ht];rw [Nat.blt_eq] at ht
            obtain ⟨bzt,ezt⟩:=wC n cs (t:=t) (by omega)
            have heq : qb v (vz t)=qb v (vz 0):=by rw [ezt,ez0,h0t t ht]
            split_ifs
            · exact uP (qC (by omega) bzt) (qC (by omega) bz0) (le_of_eq heq)
            · exact uP (qC (by omega) bz0) (qC (by omega) bzt) (le_of_eq heq.symm)
          · rw [if_neg ht];exact hzeroAff
        · rw [if_neg hz2];exact hzeroAff
    · rw [if_neg hc16]
      by_cases hc76 : Nat.blt cid 76=true
      · rw [if_pos hc76]
        set rel:=cid - 16
        set t:=rel / 12
        set sub:=rel % 12
        by_cases ht : Nat.blt t st.length=true
        · rw [if_pos ht];rw [Nat.blt_eq] at ht
          have ht5 : t < 5:=by omega
          set s:=st.getD t ⟨1,1,0⟩
          have hv_t:=htr.hvalid t ht
          obtain ⟨hdm1,hdmdx,hdx9,hzero,hpdm,hpdx,h11⟩:=qc hv_t
          have he_dm : qf (cs.getD t qT)=s.dm:=htr.hdm t ht
          have he_dx : qV (cs.getD t qT)=s.dx:=htr.hdx t ht
          have hzp_lb : s.zp ≤ n - 2*qA (cs.getD t qT):=htr.hzp_lb t ht
          have hzp_z : s.zp=0 → n - 2*qA (cs.getD t qT)=0:=htr.hzp_zero t ht
          by_cases hs0 : Nat.beq sub 0=true
          · rw [if_pos hs0]
            obtain ⟨bzt,ezt⟩:=wC n cs ht5
            have bzt32 : qI 32 (vz t):=qC (by omega) bzt
            by_cases p0 : Nat.beq s.zp 0=true
            · rw [if_pos p0];rw [Nat.beq_eq] at p0
              change qI 64 (yj (vz t) (y3 0)) ∧ 0 ≤ qb v (yj (vz t) (y3 0))
              apply uP bzt32 (yg (by decide))
              rw [ezt,zx v (by decide),hzp_z p0];norm_num
            · rw [if_neg p0];by_cases p1 : Nat.beq s.zp 1=true
              · rw [if_pos p1];rw [Nat.beq_eq] at p1
                change qI 64 (yj (y3 1) (vz t)) ∧ 0 ≤ qb v (yj (y3 1) (vz t))
                apply uP (yg (by decide)) bzt32
                rw [zx v (by decide),ezt]
                have : 1 ≤ n - 2*qA (cs.getD t qT):=by omega
                exact_mod_cast this
              · rw [if_neg p1];by_cases p2 : Nat.beq s.zp 2=true
                · rw [if_pos p2];rw [Nat.beq_eq] at p2
                  change qI 64 (yj (y3 2) (vz t)) ∧ 0 ≤ qb v (yj (y3 2) (vz t))
                  apply uP (yg (by decide)) bzt32
                  rw [zx v (by decide),ezt]
                  have : 2 ≤ n - 2*qA (cs.getD t qT):=by omega
                  exact_mod_cast this
                · rw [if_neg p2];exact hzeroAff
          · rw [if_neg hs0]
            have hsub_ne0 : sub ≠ 0:=fun h=>hs0 (by rw [Nat.beq_eq];exact h)
            by_cases hs9 : Nat.ble sub 9=true
            · rw [if_pos hs9];rw [Nat.ble_eq] at hs9
              by_cases hcond : (Nat.blt sub s.dm||Nat.blt s.dx sub)=true
              · rw [if_pos hcond]
                simp only [Bool.or_eq_true,Nat.blt_eq] at hcond
                obtain ⟨bvc,evc⟩:=qq n cs ht5 (d:=sub) (by omega) (by omega)
                change qI 64 (yj (vc t sub) (y3 0)) ∧ 0 ≤ qb v (yj (vc t sub) (y3 0))
                apply uP (qC (by omega) bvc) (yg (by decide))
                rw [evc,zx v (by decide),hzero sub (by omega) (by omega) (by rw [he_dm,he_dx];exact hcond)]
                norm_num
              · rw [if_neg hcond];exact hzeroAff
            · rw [if_neg hs9]
              by_cases hs10 : Nat.beq sub 10=true
              · rw [if_pos hs10]
                by_cases hboth1 : (Nat.beq s.dm 1&&Nat.beq s.dx 1)=true
                · rw [if_pos hboth1]
                  simp only [Bool.and_eq_true,Nat.beq_eq] at hboth1
                  obtain ⟨bvc,evc⟩:=qq n cs ht5 (d:=1) (by omega) (by omega)
                  change qI 64 (yj (y3 2) (vc t 1)) ∧ 0 ≤ qb v (yj (y3 2) (vc t 1))
                  apply uP (yg (by decide)) (qC (by omega) bvc)
                  rw [zx v (by decide),evc]
                  exact_mod_cast h11 (by omega) (by omega)
                · rw [if_neg hboth1]
                  obtain ⟨bvdm,evdm⟩:=qq n cs ht5 (d:=s.dm) (by omega) (by omega)
                  change qI 64 (yj (y3 1) (vc t s.dm)) ∧ 0 ≤ qb v (yj (y3 1) (vc t s.dm))
                  apply uP (yg (by decide)) (qC (by omega) bvdm)
                  rw [zx v (by decide),evdm]
                  exact_mod_cast hpdm s.dm (by omega) (by omega) he_dm.symm
              · rw [if_neg hs10]
                by_cases hdx_ok : (!(Nat.beq s.dm 1&&Nat.beq s.dx 1)&&Nat.blt s.dm s.dx)=true
                · rw [if_pos hdx_ok]
                  simp only [Bool.and_eq_true,Nat.blt_eq] at hdx_ok
                  obtain ⟨bvdx,evdx⟩:=qq n cs ht5 (d:=s.dx) (by omega) (by omega)
                  change qI 64 (yj (y3 1) (vc t s.dx)) ∧ 0 ≤ qb v (yj (y3 1) (vc t s.dx))
                  apply uP (yg (by decide)) (qC (by omega) bvdx)
                  rw [zx v (by decide),evdx]
                  exact_mod_cast hpdx s.dx (by omega) (by omega) he_dx.symm
                · rw [if_neg hdx_ok];exact hzeroAff
        · rw [if_neg ht];exact hzeroAff
      · rw [if_neg hc76]
        by_cases hc301 : Nat.blt cid 301=true
        · rw [if_pos hc301]
          set rel:=cid - 76
          set t:=rel / 45
          set sub:=rel % 45
          have hsub_lt : sub < 45:=Nat.mod_lt _ (by omega)
          by_cases ht : Nat.blt t (if cyc then st.length else st.length - 1)=true
          · rw [if_pos ht];rw [Nat.blt_eq] at ht
            have ht_lt : t < st.length:=by split_ifs at ht <;> omega
            have ht5 : t < 5:=by omega
            set tn:=(t+1) % st.length
            have htn_lt : tn < st.length:=Nat.mod_lt _ (by omega)
            have htn5 : tn < 5:=by omega
            have hstep_eq:=htr.hstep t ht
            set s:=st.getD t ⟨1,1,0⟩
            set c:=cs.getD t qT
            have hv_t : qO n c:=htr.hvalid t ht_lt
            have hv_tn:=htr.hvalid tn htn_lt
            have he_dm : qf c=s.dm:=htr.hdm t ht_lt
            have he_dx : qV c=s.dx:=htr.hdx t ht_lt
            have he_dx1 : qV (cs.getD tn qT)=(st.getD tn ⟨1,1,0⟩).dx:=htr.hdx tn htn_lt
            obtain ⟨hdm1,hdmdx,hdx9,_⟩:=qc hv_t
            obtain ⟨_,_,hmonoA,ha0_zero,_⟩:=zm hv_t
            change 1 ≤ qf c at hdm1;change qf c ≤ qV c at hdmdx;change qV c ≤ 9 at hdx9
            change ∀ a < qf c - 1,a < 9 - qV c → qd c a=0 at ha0_zero
            have hantiB : ∀ u₁ u₂,1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 9 → qU n c u₂ ≤ qU n c u₁ :=
              fun u₁ u₂ h1 h12 h2=>jh hv_t h1 h12 h2
            have hzp_lb : s.zp ≤ n - 2*qA c:=htr.hzp_lb t ht_lt
            have hzp_z : s.zp=0 → n - 2*qA c=0:=htr.hzp_zero t ht_lt
            by_cases hsub36 : Nat.blt sub 36=true
            · rw [if_pos hsub36];rw [Nat.blt_eq] at hsub36
              set k:=(sub>>>2)+1
              have hk_bounds : 1 ≤ k ∧ k ≤ 9:=by
                have : sub>>>2=sub / 4:=by rw [Nat.shiftRight_eq_div_pow]
                omega
              set r:=sub&&&3
              obtain ⟨bGk,eGk⟩:=wR n cs htn5 hk_bounds.1 hk_bounds.2
              have hG_val : qb v (yE tn k)=(qK (qd c) (qU n c) k : Int):=by
                rw [eGk,hstep_eq,qo hv_t hk_bounds.1 hk_bounds.2]
              by_cases hr0 : Nat.beq r 0=true
              · rw [if_pos hr0]
                obtain ⟨bBk,eBk⟩:=wM ht5 hv_t he_dm he_dx hk_bounds.1 hk_bounds.2
                apply uP bGk (qC (by omega) bBk)
                rw [hG_val,eBk]
                suffices qK (qd c) (qU n c) k ≤ qU n c k by exact_mod_cast this
                apply zI _ _ hk_bounds.1 hk_bounds.2
                intro j hj
                exact le_trans (Nat.min_le_right _ _) (hantiB k (j+k) hk_bounds.1 (by omega) (by omega))
              · rw [if_neg hr0]
                by_cases hr1 : Nat.beq r 1=true
                · rw [if_pos hr1]
                  obtain ⟨bA9k,eA9k⟩:=wu ht5 hv_t he_dm he_dx (a:=9 - k) (by omega)
                  apply uP bGk (qC (by omega) bA9k)
                  rw [hG_val,eA9k]
                  suffices qK (qd c) (qU n c) k ≤ qd c (9 - k) by exact_mod_cast this
                  apply zI _ _ hk_bounds.1 hk_bounds.2
                  intro j hj
                  exact le_trans (Nat.min_le_left _ _) (hmonoA j (9 - k) hj (by omega))
                · rw [if_neg hr1]
                  by_cases hr2 : Nat.beq r 2=true
                  · rw [if_pos hr2]
                    set a0:=if Nat.ble (s.dm - 1) (9 - s.dx) then s.dm - 1 else 9 - s.dx
                    have ha0_eq : a0=min (s.dm - 1) (9 - s.dx):=by
                      dsimp [a0];simp only [Nat.ble_eq];split_ifs with h
                      · exact (Nat.min_eq_left h).symm
                      · exact (Nat.min_eq_right (by omega)).symm
                    by_cases ha0 : Nat.ble a0 (9 - k)=true
                    · rw [if_pos ha0];rw [Nat.ble_eq] at ha0
                      obtain ⟨bBak,eBak⟩:=wM ht5 hv_t he_dm he_dx (u:=a0+k) (by omega) (by omega)
                      apply uP bGk (qC (by omega) bBak)
                      rw [hG_val,eBak]
                      suffices qK (qd c) (qU n c) k ≤ qU n c (a0+k) by exact_mod_cast this
                      apply zI _ _ hk_bounds.1 hk_bounds.2
                      intro j hj
                      by_cases hja : j < a0
                      · have hj0 : qd c j=0:=ha0_zero j (by omega) (by omega)
                        rw [hj0];simp
                      · exact le_trans (Nat.min_le_right _ _) (hantiB (a0+k) (j+k) (by omega) (by omega) (by omega))
                    · rw [if_neg ha0];exact hzeroAff
                  · rw [if_neg hr2]
                    by_cases hzdx : (Nat.ble 1 s.zp&&Nat.blt (st.getD tn ⟨1,1,0⟩).dx k)=true
                    · rw [if_pos hzdx]
                      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hzdx
                      obtain ⟨bA9k,eA9k⟩:=wu ht5 hv_t he_dm he_dx (a:=9 - k) (by omega)
                      change qI 64 (yj (yu t s.dm s.dx (9 - k)) (y3 0)) ∧ 0 ≤ qb v (yj (yu t s.dm s.dx (9 - k)) (y3 0))
                      apply uP (qC (by omega) bA9k) (yg (by decide))
                      rw [eA9k,zx v (by decide)]
                      have hG0 : qK (qd c) (qU n c) k=0:=by
                        rw [← qo hv_t hk_bounds.1 hk_bounds.2,← hstep_eq]
                        exact yK hv_tn (by omega) hk_bounds.2
                      have hb9 : 1 ≤ qU n c 9:=w6 hv_t (by omega)
                      have hm9:=qz (qd c) (qU n c) hk_bounds.1 hk_bounds.2 (a:=9 - k) (by omega)
                      have hk9_eq : 9 - k+k=9:=by omega
                      rw [hk9_eq,hG0] at hm9
                      have hA0 : qd c (9 - k)=0:=by omega
                      rw [hA0];norm_num
                    · rw [if_neg hzdx];exact hzeroAff
            · rw [if_neg hsub36]
              have hsub_ge : 36 ≤ sub:=by
                by_contra hlt;exact hsub36 (by rw [Nat.blt_eq];omega)
              set u:=sub - 36
              set a:=u>>>1
              have ha_le : a ≤ 4:=by
                have : u>>>1=u / 2:=by rw [Nat.shiftRight_eq_div_pow]
                omega
              set r:=u&&&1
              set diffPos:=s.zp+(if Nat.beq s.dx (a+1) then 1 else 0)+(if Nat.beq s.dx (9 - a) then 1 else 0)
              set diffNeg:=(if Nat.beq s.dm (9 - a) then 1 else 0)+(if Nat.beq s.dm (a+1) then 1 else 0)
              set cA : Int:=(if Nat.beq s.dm (a+1) then 1 else 0) - (if Nat.beq s.dx (9 - a) then 1 else 0)
              set cB : Int:=-(if Nat.beq s.dm (9 - a) then 1 else 0)+(if Nat.beq s.dx (a+1) then 1 else 0)
              set diffLb : Int:=(s.zp : Int)+cB - cA
              have hdiff_eq : (diffPos : Int) - (diffNeg : Int)=diffLb:=by
                dsimp only [diffPos,diffNeg,diffLb,cA,cB]
                split_ifs <;> omega
              have hdiff_bnd : diffNeg ≤ 2:=by dsimp [diffNeg];split_ifs <;> omega
              have hBA_diff : (qU n c (9 - a) : Int) - (qd c a : Int) =
                  ((n - 2*qA c : Nat) : Int)+cB - cA:=by
                have eA:=(zm hv_t).1 a (by omega)
                have eB:=vQ hv_t (u:=9 - a) (by omega) (by omega)
                have hsub1 : 9 - (9 - a)=a:=by omega
                have hsub2 : 10 - (9 - a)=a+1:=by omega
                rw [hsub1,hsub2] at eB
                have hcA_eq : cA=(if qf c=a+1 then (1:Int) else 0) - (if qV c=9 - a then 1 else 0):=by
                  dsimp [cA];simp only [Nat.beq_eq,he_dm,he_dx]
                have hcB_eq : cB = -(if qf c=9 - a then (1:Int) else 0)+(if qV c=a+1 then 1 else 0):=by
                  dsimp [cB];simp only [Nat.beq_eq,he_dm,he_dx]
                linarith
              obtain ⟨bAa,eAa⟩:=wu ht5 hv_t he_dm he_dx (a:=a) (by omega)
              obtain ⟨bB9a,eB9a⟩:=wM ht5 hv_t he_dm he_dx (u:=9 - a) (by omega) (by omega)
              by_cases hr0 : Nat.beq r 0=true
              · rw [if_pos hr0]
                obtain ⟨bGodd,eGodd⟩:=wR n cs htn5 (k:=9 - 2*a) (by omega) (by omega)
                have hG_odd : qb v (yE tn (9 - 2*a))=(qK (qd c) (qU n c) (9 - 2*a) : Int):=by
                  rw [eGodd,hstep_eq,qo hv_t (by omega) (by omega)]
                by_cases hdp : Nat.ble diffNeg diffPos=true
                · rw [if_pos hdp];rw [Nat.ble_eq] at hdp
                  have hle_AB : qd c a ≤ qU n c (9 - a):=by
                    have hzb : (s.zp : Int) ≤ ((n - 2*qA c : Nat) : Int):=by exact_mod_cast hzp_lb
                    have : (qd c a : Int) ≤ (qU n c (9 - a) : Int):=by omega
                    exact Int.ofNat_le.1 this
                  apply uP (qC (by omega) bAa) bGodd
                  rw [eAa,hG_odd]
                  exact_mod_cast jB ha_le hle_AB
                · rw [if_neg hdp]
                  have hdp_lt : diffPos < diffNeg:=by
                    by_contra hge;exact hdp (by rw [Nat.ble_eq];omega)
                  by_cases hzp0 : Nat.beq s.zp 0=true
                  · rw [if_pos hzp0];rw [Nat.beq_eq] at hzp0
                    have hz0_eq:=hzp_z hzp0
                    have hle_BA : qU n c (9 - a) ≤ qd c a:=by
                      have hzb : ((n - 2*qA c : Nat) : Int)=0:=by exact_mod_cast hz0_eq
                      have hp0 : (s.zp : Int)=0:=by exact_mod_cast hzp0
                      have : (qU n c (9 - a) : Int) ≤ (qd c a : Int):=by omega
                      exact Int.ofNat_le.1 this
                    apply uP (qC (by omega) bB9a) bGodd
                    rw [eB9a,hG_odd]
                    have hm:=qz (qd c) (qU n c) (k:=9 - 2*a) (a:=a) (by omega) (by omega) (by omega)
                    have heq : a+(9 - 2*a)=9 - a:=by omega
                    rw [heq] at hm
                    have : qU n c (9 - a) ≤ qK (qd c) (qU n c) (9 - 2*a):=by omega
                    exact_mod_cast this
                  · rw [if_neg hzp0]
                    rw [zqM_eq]
                    have hd_eq : (-((diffNeg - diffPos : Nat) : Int))=diffLb:=by omega
                    rw [hd_eq]
                    have hdiff_abs : diffLb.natAbs ≤ 8:=by omega
                    obtain ⟨bAd,eAd⟩:=zc v (M:=20) (K:=8) (by decide) hdiff_abs bAa
                    apply uP (qC (by omega) bAd) bGodd
                    rw [eAd,eAa,hG_odd]
                    have hm:=qz (qd c) (qU n c) (k:=9 - 2*a) (a:=a) (by omega) (by omega) (by omega)
                    have heq : a+(9 - 2*a)=9 - a:=by omega
                    rw [heq] at hm
                    have hzb : (s.zp : Int) ≤ ((n - 2*qA c : Nat) : Int):=by exact_mod_cast hzp_lb
                    have hmin_int : (qd c a : Int)+diffLb ≤ ((min (qd c a) (qU n c (9 - a)) : Nat) : Int):=by
                      by_cases hcmp : qd c a ≤ qU n c (9 - a)
                      · rw [Nat.min_eq_left hcmp];linarith
                      · rw [Nat.min_eq_right (by omega)];linarith
                    have hm_int : ((min (qd c a) (qU n c (9 - a)) : Nat) : Int) ≤ (qK (qd c) (qU n c) (9 - 2*a) : Int):=by
                      exact_mod_cast hm
                    linarith
              · rw [if_neg hr0]
                by_cases ha4 : Nat.blt a 4=true
                · rw [if_pos ha4];rw [Nat.blt_eq] at ha4
                  obtain ⟨bGev,eGev⟩:=wR n cs htn5 (k:=8 - 2*a) (by omega) (by omega)
                  by_cases hdp : Nat.ble diffNeg diffPos=true
                  · rw [if_pos hdp];rw [Nat.ble_eq] at hdp
                    have hle_AB : qd c a ≤ qU n c (9 - a):=by
                      have hzb : (s.zp : Int) ≤ ((n - 2*qA c : Nat) : Int):=by exact_mod_cast hzp_lb
                      have : (qd c a : Int) ≤ (qU n c (9 - a) : Int):=by omega
                      exact Int.ofNat_le.1 this
                    apply uP bGev (qC (by omega) bB9a)
                    rw [eGev,hstep_eq,qo hv_t (by omega) (by omega),eB9a]
                    exact_mod_cast ye hmonoA hantiB ha4 hle_AB (le_refl _)
                  · rw [if_neg hdp]
                    have hdp_lt : diffPos < diffNeg:=by
                      by_contra hge;exact hdp (by rw [Nat.ble_eq];omega)
                    by_cases hzp0 : Nat.beq s.zp 0=true
                    · rw [if_pos hzp0];rw [Nat.beq_eq] at hzp0
                      have hz0_eq:=hzp_z hzp0
                      have hle_BA : qU n c (9 - a) ≤ qd c a:=by
                        have hzb : ((n - 2*qA c : Nat) : Int)=0:=by exact_mod_cast hz0_eq
                        have hp0 : (s.zp : Int)=0:=by exact_mod_cast hzp0
                        have : (qU n c (9 - a) : Int) ≤ (qd c a : Int):=by omega
                        exact Int.ofNat_le.1 this
                      apply uP bGev (qC (by omega) bAa)
                      rw [eGev,hstep_eq,qo hv_t (by omega) (by omega),eAa]
                      exact_mod_cast ye hmonoA hantiB ha4 (le_refl _) hle_BA
                    · rw [if_neg hzp0]
                      rw [zqP_eq]
                      have hnd_eq : ((diffNeg - diffPos : Nat) : Int)=-diffLb:=by omega
                      rw [hnd_eq]
                      have hndiff_abs : (-diffLb).natAbs ≤ 8:=by omega
                      obtain ⟨bBd,eBd⟩:=zc v (M:=20) (K:=8) (by decide) hndiff_abs bB9a
                      apply uP bGev (qC (by omega) bBd)
                      rw [eGev,hstep_eq,qo hv_t (by omega) (by omega),eBd,eB9a]
                      have hC_eq : ((qU n c (9 - a)+(diffNeg - diffPos) : Nat) : Int)=(qU n c (9 - a) : Int) + -diffLb:=by
                        omega
                      rw [← hC_eq]
                      suffices qK (qd c) (qU n c) (8 - 2*a) ≤ qU n c (9 - a)+(diffNeg - diffPos) by
                        exact_mod_cast this
                      apply ye hmonoA hantiB ha4
                      · have hzb : (s.zp : Int) ≤ ((n - 2*qA c : Nat) : Int):=by exact_mod_cast hzp_lb
                        have : (qd c a : Int) ≤ ((qU n c (9 - a)+(diffNeg - diffPos) : Nat) : Int):=by
                          rw [hC_eq];linarith
                        exact Int.ofNat_le.1 this
                      · omega
                · rw [if_neg ha4];exact hzeroAff
          · rw [if_neg ht];exact hzeroAff
        · rw [if_neg hc301];exact hzeroAff
lemma uA {n:Nat} {cyc:Bool} {zmode:Nat} {st : List ze} {cs : List qE}
    (htr : yJ n cyc zmode st cs)
    {t k a : Nat} (ht : t < (if cyc then st.length else st.length - 1))
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (ha : k=9 ∨ a < 9 - k) :
    let s:=st.getD t ⟨1,1,0⟩
    ∃ b ∈ jc st.length t s.dm s.dx k a,y5 (yO n cs) b:=by
  dsimp only
  set v:=yO n cs
  set tn:=(t+1) % st.length
  set s:=st.getD t ⟨1,1,0⟩
  set c:=cs.getD t qT
  have hlen2:=htr.hlen2
  have hlen5:=htr.hlen5
  have ht_lt : t < st.length:=by split_ifs at ht <;> omega
  have ht5 : t < 5:=by omega
  have htn5 : tn < 5:=by have:=Nat.mod_lt (t+1) (by omega : 0 < st.length);omega
  have hv_t:=htr.hvalid t ht_lt
  have he_dm : qf c=s.dm:=htr.hdm t ht_lt
  have he_dx : qV c=s.dx:=htr.hdx t ht_lt
  have hstep_eq:=htr.hstep t ht
  obtain ⟨_,_,hmonoA,_⟩:=zm hv_t
  have hantiB : ∀ u₁ u₂,1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 9 → qU n c u₂ ≤ qU n c u₁ :=
    fun u₁ u₂ h1 h12 h2=>jh hv_t h1 h12 h2
  obtain ⟨bGk,eGk⟩:=wR n cs htn5 hk1 hk9
  have hG_val : qb v (yE tn k)=(qK (qd c) (qU n c) k : Int):=by
    rw [eGk,hstep_eq,qo hv_t hk1 hk9]
  unfold jc
  simp only [Nat.beq_eq]
  by_cases hk_eq9 : k=9
  · subst hk_eq9
    simp only [↓reduceIte]
    have hG9 : qK (qd c) (qU n c) 9=min (qd c 0) (qU n c 9):=rfl
    obtain ⟨bA0,eA0⟩:=wu ht5 hv_t he_dm he_dx (a:=0) (by omega)
    obtain ⟨bB9,eB9⟩:=wM ht5 hv_t he_dm he_dx (u:=9) (by omega) (by omega)
    have bA0_32 : qI 32 (yu t s.dm s.dx 0):=qC (by omega) bA0
    have bB9_32 : qI 32 (y8 t s.dm s.dx 9):=qC (by omega) bB9
    by_cases hcmp : qU n c 9 ≤ qd c 0
    · refine ⟨_,List.mem_cons_self,?_⟩
      have hGeq : qb v (yE tn 9)=qb v (y8 t s.dm s.dx 9):=by
        rw [hG_val,eB9,hG9,Nat.min_eq_right hcmp]
      exact qX bB9_32 bA0_32 (by rw [eB9,eA0];exact_mod_cast hcmp)
        (qX bGk bB9_32 (le_of_eq hGeq)
        (qX bB9_32 bGk (le_of_eq hGeq.symm) (zv v)))
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      obtain ⟨bA0_1,eA0_1⟩:=zc v (M:=20) (K:=1) (k:=1) (by decide) (by decide) bA0
      have hGeq : qb v (yE tn 9)=qb v (yu t s.dm s.dx 0):=by
        rw [hG_val,eA0,hG9,Nat.min_eq_left (by omega)]
      rw [zqP_1]
      exact qX (qC (by omega) bA0_1) bB9_32 (by rw [eA0_1,eA0,eB9];dsimp [c] at hcmp;omega)
        (qX bGk bA0_32 (le_of_eq hGeq)
        (qX bA0_32 bGk (le_of_eq hGeq.symm) (zv v)))
  · rw [if_neg hk_eq9]
    have ha_lt : a < 9 - k:=ha.resolve_left hk_eq9
    obtain ⟨bAa,eAa⟩:=wu ht5 hv_t he_dm he_dx (a:=a) (by omega)
    obtain ⟨bAap1,eAap1⟩:=wu ht5 hv_t he_dm he_dx (a:=a+1) (by omega)
    obtain ⟨bBak,eBak⟩:=wM ht5 hv_t he_dm he_dx (u:=a+k) (by omega) (by omega)
    obtain ⟨bBap1k,eBap1k⟩:=wM ht5 hv_t he_dm he_dx (u:=a+1+k) (by omega) (by omega)
    obtain ⟨bAa1,eAa1⟩:=zc v (M:=20) (K:=1) (k:=1) (by decide) (by decide) bAa
    obtain ⟨bAap1_1,eAap1_1⟩:=zc v (M:=20) (K:=1) (k:=1) (by decide) (by decide) bAap1
    have bAa32 : qI 32 (yu t s.dm s.dx a):=qC (by omega) bAa
    have bAap1_32 : qI 32 (yu t s.dm s.dx (a+1)):=qC (by omega) bAap1
    have bBak32 : qI 32 (y8 t s.dm s.dx (a+k)):=qC (by omega) bBak
    have bBap1k32 : qI 32 (y8 t s.dm s.dx (a+1+k)):=qC (by omega) bBap1k
    have bAa1_32 : qI 32 (zqP (yu t s.dm s.dx a) 1):=by rw [zqP_1];exact qC (by omega) bAa1
    have bAap1_1_32 : qI 32 (zqP (yu t s.dm s.dx (a+1)) 1):=by rw [zqP_1];exact qC (by omega) bAap1_1
    by_cases h0 : qU n c (a+k) ≤ qd c a
    · refine ⟨_,List.mem_cons_self,?_⟩
      have hm:=qz (qd c) (qU n c) hk1 hk9 (a:=a) (by omega)
      rw [Nat.min_eq_right h0] at hm
      exact qX bBak32 bAa32 (by rw [eBak,eAa];exact_mod_cast h0)
        (qX bBak32 bGk (by rw [eBak,hG_val];exact_mod_cast hm) (zv v))
    · by_cases h1 : qd c (a+1)+1 ≤ qU n c (a+1+k)
      · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
        have hm:=qz (qd c) (qU n c) hk1 hk9 (a:=a+1) (by omega)
        rw [Nat.min_eq_left (by omega)] at hm
        exact qX bAap1_1_32 bBap1k32 (by rw [zqP_1,eAap1_1,eAap1,eBap1k];exact_mod_cast h1)
          (qX bAap1_32 bGk (by rw [eAap1,hG_val];exact_mod_cast hm) (zv v))
      · have hG_cross : qK (qd c) (qU n c) k=max (qd c a) (qU n c (a+1+k)):=by
          apply le_antisymm
          · apply zI _ _ hk1 hk9
            intro j hj
            by_cases hja : j ≤ a
            · exact le_trans (Nat.min_le_left _ _) (le_trans (hmonoA j a hja (by omega)) (le_max_left _ _))
            · exact le_trans (Nat.min_le_right _ _)
                (le_trans (hantiB (a+1+k) (j+k) (by omega) (by omega) (by omega)) (le_max_right _ _))
          · apply max_le
            · have hm:=qz (qd c) (qU n c) hk1 hk9 (a:=a) (by omega)
              rw [Nat.min_eq_left (by omega)] at hm;exact hm
            · have hm:=qz (qd c) (qU n c) hk1 hk9 (a:=a+1) (by omega)
              rw [Nat.min_eq_right (by omega)] at hm;exact hm
        by_cases h2 : qU n c (a+1+k) ≤ qd c a
        · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
          have hGeq : qb v (yE tn k)=qb v (yu t s.dm s.dx a):=by
            rw [hG_val,eAa,hG_cross,Nat.max_eq_left h2]
          exact qX bAa1_32 bBak32 (by rw [zqP_1,eAa1,eAa,eBak];dsimp [c] at h0;omega)
            (qX bBap1k32 bAa32 (by rw [eBap1k,eAa];exact_mod_cast h2)
            (qX bGk bAa32 (le_of_eq hGeq)
            (qX bAa32 bGk (le_of_eq hGeq.symm) (zv v))))
        · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),?_⟩
          have hGeq : qb v (yE tn k)=qb v (y8 t s.dm s.dx (a+1+k)):=by
            rw [hG_val,eBap1k,hG_cross,Nat.max_eq_right (by omega)]
          exact qX bAa1_32 bBak32 (by rw [zqP_1,eAa1,eAa,eBak];dsimp [c] at h0;omega)
            (qX bAa1_32 bBap1k32 (by rw [zqP_1,eAa1,eAa,eBap1k];dsimp [c] at h2;omega)
            (qX bBap1k32 bAap1_32 (by rw [eBap1k,eAap1];dsimp [c] at h1;omega)
            (qX bGk bBap1k32 (le_of_eq hGeq)
            (qX bBap1k32 bGk (le_of_eq hGeq.symm) (zv v)))))
lemma uu {n:Nat} {cyc:Bool} {st : List ze} {cs : List qE}
    (htr : yJ n cyc 2 st cs)
    (hne : cs.getD 1 qT ≠ cs.getD 0 qT)
    (hsame : (st.getD 1 ⟨1,1,0⟩).dm=(st.getD 0 ⟨1,1,0⟩).dm ∧
             (st.getD 1 ⟨1,1,0⟩).dx=(st.getD 0 ⟨1,1,0⟩).dx) :
    let s0:=st.getD 0 ⟨1,1,0⟩
    ∃ d ∈ List.range' s0.dm (s0.dx+1 - s0.dm),
      y5 (yO n cs) [yj (zqP (vc 0 d) 1) (vc 1 d)]:=by
  dsimp only
  set c0:=cs.getD 0 qT
  set c1:=cs.getD 1 qT
  set s0:=st.getD 0 ⟨1,1,0⟩
  have hlen2:=htr.hlen2
  have hv0:=htr.hvalid 0 (by omega)
  have hv1:=htr.hvalid 1 (by omega)
  obtain ⟨hdm1,hdmdx,hdx9,hz0,_⟩:=qc hv0
  obtain ⟨_,_,_,hz1,_⟩:=qc hv1
  have he_dm0 : qf c0=s0.dm:=htr.hdm 0 (by omega)
  have he_dx0 : qV c0=s0.dx:=htr.hdx 0 (by omega)
  have he_dm1 : qf c1=s0.dm:=(htr.hdm 1 (by omega)).trans hsame.1
  have he_dx1 : qV c1=s0.dx:=(htr.hdx 1 (by omega)).trans hsame.2
  change 1 ≤ qf c0 at hdm1;change qf c0 ≤ qV c0 at hdmdx;change qV c0 ≤ 9 at hdx9
  have hs0_1 : 1 ≤ s0.dm:=by omega
  have hs0_9 : s0.dx ≤ 9:=by omega
  have hz_eq:=htr.hzmode2 rfl 1 (by omega)
  have hsum_eq : qA c1=qA c0:=by
    have:=hv0.2.1;have:=hv1.2.1
    generalize qA c0=l0 at *;generalize qA c1=l1 at *;omega
  by_cases hex : ∃ (d:Nat) (_ : s0.dm ≤ d) (_ : d ≤ s0.dx),c0 ⟨d - 1,by omega⟩ + 1 ≤ c1 ⟨d - 1,by omega⟩
  · obtain ⟨d,hd1,hd2,hlt⟩:=hex
    refine ⟨d,List.mem_range'.2 ⟨d - s0.dm,by omega,by omega⟩,?_⟩
    obtain ⟨bv0,ev0⟩:=qq n cs (t:=0) (d:=d) (by omega) (by omega) (by omega)
    obtain ⟨bv1,ev1⟩:=qq n cs (t:=1) (d:=d) (by omega) (by omega) (by omega)
    obtain ⟨bv0_1,ev0_1⟩:=zc (yO n cs) (M:=1) (K:=1) (k:=1) (by decide) (by decide) bv0
    rw [zqP_1]
    exact qX (qC (by omega) bv0_1) (qC (by omega) bv1)
      (by rw [ev0_1,ev0,ev1];exact_mod_cast hlt) (zv _)
  · exfalso
    have hle_all : ∀ (i : Fin 9),c1 i ≤ c0 i:=by
      intro i
      by_cases hin : s0.dm ≤ i.1+1 ∧ i.1+1 ≤ s0.dx
      · by_cases hle : c1 i ≤ c0 i
        · exact hle
        · exfalso;apply hex
          refine ⟨i.1+1,hin.1,hin.2,?_⟩
          have hi_eq : (⟨i.1+1 - 1,by omega⟩ : Fin 9)=i:=by ext;simp
          rw [hi_eq];omega
      · have hout : i.1+1 < qf c1 ∨ qV c1 < i.1+1:=by omega
        have hc1_0 : c1 ⟨i.1+1 - 1,by omega⟩ = 0:=hz1 (i.1+1) (by omega) (by omega) hout
        have hi_eq : (⟨i.1+1 - 1,by omega⟩ : Fin 9)=i:=by ext;simp
        rw [hi_eq] at hc1_0;omega
    have l0:=hle_all 0;have l1:=hle_all 1;have l2:=hle_all 2
    have l3:=hle_all 3;have l4:=hle_all 4;have l5:=hle_all 5
    have l6:=hle_all 6;have l7:=hle_all 7;have l8:=hle_all 8
    unfold qA at hsum_eq
    generalize h0 : c0 0=a0 at l0 hsum_eq;generalize h0' : c1 0=b0 at l0 hsum_eq
    generalize h1 : c0 1=a1 at l1 hsum_eq;generalize h1' : c1 1=b1 at l1 hsum_eq
    generalize h2 : c0 2=a2 at l2 hsum_eq;generalize h2' : c1 2=b2 at l2 hsum_eq
    generalize h3 : c0 3=a3 at l3 hsum_eq;generalize h3' : c1 3=b3 at l3 hsum_eq
    generalize h4 : c0 4=a4 at l4 hsum_eq;generalize h4' : c1 4=b4 at l4 hsum_eq
    generalize h5 : c0 5=a5 at l5 hsum_eq;generalize h5' : c1 5=b5 at l5 hsum_eq
    generalize h6 : c0 6=a6 at l6 hsum_eq;generalize h6' : c1 6=b6 at l6 hsum_eq
    generalize h7 : c0 7=a7 at l7 hsum_eq;generalize h7' : c1 7=b7 at l7 hsum_eq
    generalize h8 : c0 8=a8 at l8 hsum_eq;generalize h8' : c1 8=b8 at l8 hsum_eq
    apply hne
    ext i
    fin_cases i
    · change c1 0=c0 0;rw [h0,h0'];omega
    · change c1 1=c0 1;rw [h1,h1'];omega
    · change c1 2=c0 2;rw [h2,h2'];omega
    · change c1 3=c0 3;rw [h3,h3'];omega
    · change c1 4=c0 4;rw [h4,h4'];omega
    · change c1 5=c0 5;rw [h5,h5'];omega
    · change c1 6=c0 6;rw [h6,h6'];omega
    · change c1 7=c0 7;rw [h7,h7'];omega
    · change c1 8=c0 8;rw [h8,h8'];omega
private lemma jb {arg:Nat} (harg : arg < 30) (i : Fin 9) :
    (vR.getD arg []).getD i.1 0 =
      qn ⟨arg / 5,by omega⟩ ⟨arg % 5,by omega⟩ i ∧
    (vR.getD arg []).getD i.1 0 ≤ 2:=by
  interval_cases arg <;> fin_cases i <;> decide +revert
private lemma jT {xs : List Nat} {f g : Nat → Aff} {k:Nat} (hk : k ∈ xs) :
    f k ∈ xs.foldr (fun j acc=>f j :: g j :: acc) [] ∧
    g k ∈ xs.foldr (fun j acc=>f j :: g j :: acc) []:=by
  induction xs with
  | nil=>cases hk
  | cons j js ih =>
    rcases List.mem_cons.1 hk with rfl | hrest
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1,h2⟩:=ih hrest
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
lemma vX {n:Nat} {cs : List qE} {arg:Nat} (harg : arg < 30)
    (hz1 : 1 ≤ n - 2*qA (cs.getD 0 qT))
    (href : ∀ neg ∈ zw arg,qI 64 neg → ¬ (0 ≤ qb (yO n cs) neg)) :
    let c0:=cs.getD 0 qT
    let f : Fin 6:=⟨arg / 5,by omega⟩
    let p : Fin 5:=⟨arg % 5,by omega⟩
    c0=qW f p (n - 2*qA c0) (c0 2 - qn f p 2):=by
  dsimp only
  set c0:=cs.getD 0 qT
  set z0:=n - 2*qA c0
  set v:=yO n cs
  set f : Fin 6:=⟨arg / 5,by omega⟩
  set p : Fin 5:=⟨arg % 5,by omega⟩
  set row:=vR.getD arg []
  obtain ⟨bz0,ez0⟩:=wC n cs (t:=0) (by omega)
  change qb v (vz 0)=(z0:Int) at ez0
  obtain ⟨bz0_m1,ez0_m1⟩:=zc v (M:=1) (K:=1) (k:=-1) (by decide) (by decide) bz0
  have h2 : qn f p 2 ≤ c0 2:=by
    obtain ⟨heq2,hb2⟩:=jb harg ⟨2,by decide⟩
    dsimp only at heq2 hb2
    obtain ⟨bvc3,evc3⟩:=qq n cs (t:=0) (d:=3) (by omega) (by omega) (by omega)
    obtain ⟨bvc3_1,evc3_1⟩:=zc v (M:=1) (K:=1) (k:=1) (by decide) (by decide) bvc3
    have hb_cst : qI 32 ⟨row.getD 2 0,0⟩:=yg (c:=(row.getD 2 0 : Int)) (by dsimp [row];omega)
    have he_cst : qb v ⟨row.getD 2 0,0⟩=(row.getD 2 0 : Int):=
      zx v (c:=(row.getD 2 0 : Int)) (by dsimp [row,B16];omega)
    obtain ⟨hb_neg,he_neg⟩:=jF v (by decide : 32+32 < B16)
      (qC (by omega) bvc3_1) hb_cst
    have hneg:=href _ List.mem_cons_self (by rw [zqP_1];exact hb_neg)
    rw [zqP_1,he_neg,he_cst,evc3_1,evc3] at hneg
    dsimp [row] at hneg
    rw [heq2] at hneg
    change ¬ (0 ≤ (qn f p 2 : Int) - ((c0 2 : Int)+1)) at hneg
    omega
  have hpair : ∀ (i : Fin 9),i.1 ∈ kC →
      c0 i=qn f p i+(if i.1=1 ∨ i.1=3 ∨ i.1=5 ∨ i.1=7 then z0 - 1 else 0):=by
    intro i hi
    obtain ⟨heqi,hbi⟩:=jb harg i
    obtain ⟨bvci,evci⟩:=qq n cs (t:=0) (d:=i.1+1) (by omega) (by omega) (by omega)
    have hi_eq : (⟨i.1+1 - 1,by omega⟩ : Fin 9)=i:=by ext;simp
    rw [hi_eq] at evci
    set tgtNat : Nat:=qn f p i+(if i.1=1 ∨ i.1=3 ∨ i.1=5 ∨ i.1=7 then z0 - 1 else 0)
    have htgt : qI 10 (zl row i.1) ∧ qb v (zl row i.1)=(tgtNat:Int):=by
      unfold zl
      have hb_base : qI 2 ⟨row.getD i.1 0,0⟩ :=
        (vy v (c:=(row.getD i.1 0 : Int)) (M:=2) (by dsimp [row];omega) (by decide)).1
      have he_base : qb v ⟨row.getD i.1 0,0⟩=(qn f p i : Int):=by
        have hzx : qb v ⟨row.getD i.1 0,0⟩=(row.getD i.1 0 : Int):=
          zx v (c:=(row.getD i.1 0 : Int)) (by dsimp [row,B16];omega)
        rw [hzx];dsimp [row];exact_mod_cast heqi
      simp only [Bool.or_eq_true,Nat.beq_eq]
      by_cases hodd : ((i.1=1 ∨ i.1=3) ∨ i.1=5) ∨ i.1=7
      · rw [if_pos hodd]
        have hodd' : i.1=1 ∨ i.1=3 ∨ i.1=5 ∨ i.1=7:=by omega
        rw [zqM_1]
        obtain ⟨bt,et⟩:=qj v (by decide) hb_base bz0_m1
        refine ⟨qC (by omega) bt,?_⟩
        rw [et,he_base,ez0_m1,ez0]
        dsimp [tgtNat];rw [if_pos hodd']
        generalize z0=zz at hz1 ⊢;omega
      · rw [if_neg hodd]
        have hodd' : ¬ (i.1=1 ∨ i.1=3 ∨ i.1=5 ∨ i.1=7):=by omega
        refine ⟨qC (by omega) hb_base,?_⟩
        rw [he_base];dsimp [tgtNat];rw [if_neg hodd'];simp
    obtain ⟨bvc_1,evc_1⟩:=zc v (M:=1) (K:=1) (k:=1) (by decide) (by decide) bvci
    obtain ⟨btgt_1,etgt_1⟩:=zc v (M:=10) (K:=1) (k:=1) (by decide) (by decide) htgt.1
    obtain ⟨bm1,em1⟩:=jF v (by decide : 32+32 < B16)
      (qC (by omega) bvc_1) (qC (by omega) htgt.1)
    obtain ⟨bm2,em2⟩:=jF v (by decide : 32+32 < B16)
      (qC (by omega) btgt_1) (qC (by omega) bvci)
    have hmem1 : yj (zqP (vc 0 (i.1+1)) 1) (zl row i.1) ∈ zw arg:=by
      unfold zw
      exact List.mem_cons_of_mem _ (jT (f:=fun j=>yj (zqP (vc 0 (j+1)) 1) (zl row j))
        (g:=fun j=>yj (zqP (zl row j) 1) (vc 0 (j+1))) hi).1
    have hmem2 : yj (zqP (zl row i.1) 1) (vc 0 (i.1+1)) ∈ zw arg:=by
      unfold zw
      exact List.mem_cons_of_mem _ (jT (f:=fun j=>yj (zqP (vc 0 (j+1)) 1) (zl row j))
        (g:=fun j=>yj (zqP (zl row j) 1) (vc 0 (j+1))) hi).2
    have r1:=href _ hmem1 (by rw [zqP_1];exact bm1)
    have r2:=href _ hmem2 (by rw [zqP_1];exact bm2)
    dsimp only [v] at r1 r2 em1 em2 etgt_1 evc_1 htgt evci
    rw [zqP_1,em1,htgt.2,evc_1,evci] at r1
    rw [zqP_1,em2,evci,etgt_1,htgt.2] at r2
    change ¬ (0 ≤ (tgtNat:Int) - ((c0 i : Int)+1)) at r1
    change ¬ (0 ≤ (c0 i : Int) - ((tgtNat:Int)+1)) at r2
    dsimp only [tgtNat] at r1 r2
    generalize c0 i=ci at r1 r2 ⊢
    omega
  ext i
  fin_cases i
  · simpa [qW] using hpair 0 (by decide)
  · simpa [qW] using hpair 1 (by decide)
  · simp only [qW];dsimp;omega
  · simpa [qW] using hpair 3 (by decide)
  · simpa [qW] using hpair 4 (by decide)
  · simpa [qW] using hpair 5 (by decide)
  · simpa [qW] using hpair 6 (by decide)
  · simpa [qW] using hpair 7 (by decide)
  · simpa [qW] using hpair 8 (by decide)
def dictTree : qR Nat :=
  .node
    (.node
    (.node
    (.node
    (.node
    (.node (.leaf 0x64164a00003800800064d23864500300025e00802001064300000465400700000a00065065025a00800400064b64f0da01400001705900064800064264200000900c000000005640000008000020008010000640640058058000000000001) (.leaf 0x82507607c05800805265c04f00003d83f03c01201c1720160f801402801200000f00000d2ce00803600802c008039002172000027000a4aa36946a2a820a230d6a16064a001898d2a298b20358ae11d83a85b80d90d8076577eb79879864a789))
    (.node (.leaf 0x27a0080140040588551d98547aa83d76c70c6a36ec0b869201264968660d10c05e6aa01803201406400c04400c7fa00805100023e7e966076366b7617b975c09668207865f00064924a6456c12410000236470076520066410040aa71e0516d1) (.leaf 0x403070e0296c502409a02403a02464701f21e01e64701b9e301891701801801864701503a01406e01279c00e01400e13400c2d60082a600801e00800c006647005002005645004278004276004270004b9600200e002079000074000037000)))
    (.node
    (.node (.leaf 0x1e01003800c0750000276c56fb6a864865e11a00402400000d00011e6b466367f02c6616b764d03e0180d200800500064765505000c04c00a74b72674964901064466522871a01071801009a68201e64967d3850000ab0000a426e00802c707) (.leaf 0x2be00828e00803000801800800c00815c00600200627a0042740040110046d8002733000038000034000793b2367cb10b0eb02af6af6831aaf831a99873a92b30a857f4a02a47a0112c9ed1869eb7409dc68f9a11bc980ad19419c4922aef8fc))
    (.node (.leaf 0x9566440045c964c2536722210001710000cb0000a11880986410566fb04a74f02d78f02800202880b01b06601400401203601064000e01c00e28400801c00626e0040bd00009d0006429319359277208ff0578c592c8487a17a18c270b0126eb) (.leaf 0xb4d75ac1a752b8775281075004c736bd26ff0506fd6496f77756f59296ef73e6ec0046cf6c96c91166b42686adc516a984869b10e69a26a698068697aae6899dd6898e06891f268495d67fc7967c87a67a0066719556696e866964e66967b667))))
    (.node
    (.node
    (.node (.leaf 0x6bf04600000701c00200401800002f00000669367b01c00401800600265200065a03401426400400001900065506c07601001409e68268864465600a26a0080180040020026970140084c9000028687002266008268008264008260004004014) (.leaf 0x88777275b74c20c744899743ab773f7e472e0027216416ff9b56eb2356cd0026c304c6b46656b32606ae7d76a2aab67a64067277666584e65a69065826a65101e6510086510206492666468396440046407115a56c354168a36564c24f000236))
    (.node (.leaf 0x6dd01803401805e01601c01069900d06800c65900a26a0046590026650002358be7ab82d04f8096707c07cc7a368873688272268f6ed0076ea89b6a77ea69501868d22665d00464673424172c1d98341570000ed00006965c05b08c03a76a026) (.leaf 0x6e80006d2000152000060000055000ccdcccc61cc4cd0cae800caa245c7eaf5c758e7c4ca60c1bbfcbfc585be587bb83a05b48c21b31cbeb2dc01b0ac6cb03076ad70aba9ba81a8d034a498cca3bc5ea34ca89ef9f49e60f49e5c609b899b9b7)))
    (.node
    (.node (.leaf 0x7d97dd7ca7c67d467b69e66064a65e64864404808e00007700005368103a00001c6e301a01800c27600801000664300266c0007067960587316e26e20986a66816816de64726064664b04e02202864101503801003400c03400811a72a69c6a1) (.leaf 0x72903e00003bb420396e4039bb402476b0248160200080201c801a0080186e40150680100340109be00e00100b7df00a2880089540066ae0066a400602400627200417700007100006a00006400002b000bc2bc1ac0b55b36b3eb85b14ba3ab3))
    (.node (.leaf 0x2d9c20280040266ff02067801d00001b99101865701580401065500d98500c7c30087290080010076650067a60000809b99bb99501a9129b08b107c86e16c86984a84a1a882f6ee81a87a80a7ac7ac1c87a277f79764775c6477500b874a) (.leaf 0x4804a078040a7003ca2d03c22003cb1803b6d6035b2503200203000402e00002b99d02a98302874202869c02769b02565102400402468c022014022c6f02003402001602064c01fc6801e01801e65701da1001c00101b08201aa5601892a018)))))
    (.node
    (.node
    (.node
    (.node (.leaf 0x800265600664a00e64065700f00001000c00200000800400001601e00c64000264665a64364301001000265900400400006166366625c00401a00c00004101600c01000464e66400264908000864600506800800001202a66101601623c645) (.leaf 0x8c00005c00003a000a5ea9166ba82130a6e8d3a5a724a2ea6ba1e73b9bf9d695200c94e95f94416a93fa8493407490489a8fe7938c86fc86a03a86164383ea178260078221918188118116437fd23b7f7a5f7d60047c87c57b3a6179b22275f))
    (.node (.leaf 0x3601402601207c00800100589089886c82e84c7b37c176824d73c16c6c810e6b404c68968367a0043856800dd8860d803401c70801801e01400e00e27800866600669f00200a00207200013688478880e8757f868d73f0787396a36f60386f0) (.leaf 0x386fd7ea6f9c9a6f56406e702a6e30ec6daabf6d86856d56a26d20046d00026cb8c06ca03c6ca8896c90626bf27c6b60186a400269dbf069a003699266698068694a4568d21a67564466200965e6e865c0146527186440626416b95edb27569)))
    (.node
    (.node (.leaf 0xc86922686460506460045ed04e00c6690000606c86b86b86cc66065c65565f64100001169900300000268f0007807607777256db70526264665b0750000552740087160060087876d066a00006701e0580846ab22465d2446450060001c3669) (.leaf 0x66e73709670a0027039bd702a956f417f6f18796e56436e51866e00276db0086b91c26b00086a56696959cb68d72467e20a67d64a67901e65f00e6592666517ce64d8d4644a62641a276410806416c25416bb22100021766912e00011e12a0f8))
    (.node (.leaf 0x10030040019590000dd0000b398f7849438d188c7b486b0028447ce8406f57bc8067b17326f46936e79896da0246b369566c07266b98665f01664966d38565d24166918400612c65209907e07009004865c03f01c03401802064c01308000c) (.leaf 0xab40006b600003e00003c00002100002cd86d76d7fd94d77d1bd71d23d6dc63d5f272d50d2ad46be9cfbd7ccf0c17c3ab17c208c4c06791bfe843ba47b4ba1b68b56b45b45d67af366baecc52ad8baeace041ac989aa9cd1fa8a192a7576ba18))))
    (.node
    (.node
    (.node (.leaf 0x6b207300003e6476be00765e24064509864167b0027147130466c000264a65b0fd0580720320320080062680046706fe0666e067c64708064603a0106576b102a6587046a868f69e07e66a68b64e64a6446420e826c00802800401b000004365) (.leaf 0x22166b9db6646a966295a65c00665226265175364d00c64708564366d60d6965ed6d35a567d34167d29964c25b65c0fd0000b312206065e05d00a04400a040a3d03c64103a64c0337310287a90240080226470216cc01c69e01c00401a038018))
    (.node (.leaf 0x90a9088b087e85085086383c04482377b7f57e67c57107106436e72726ad8306a58776a068b67822267570866075e2412e119d66d0fd6e409d00008b66d07501e05600004577b04269103584b0240300201cc0168e9010647009641007000004) (.leaf 0xa9e16482812164710da0b0fdd090f06410ed6d60dd0000c36e40bd17e0aacd509a73f0996ef0996d609969107d00007d00007807a06e02006e65f06a64c06369105907805669a05500804265903571d02f71c02f64702f00202c725028b39025)))
    (.node
    (.node (.leaf 0x74774708472f64371926469425a69421768e01564400007164c03700203665200404a0046510030010017297520c074a74674600470c7356f01e06e66476b167a65564e64e0686466910bd6800996800550080247ed01c04a0140d200c04c00c) (.leaf 0xaf294fa7694018a93cc0f92e8719161968efb738e40048cfb4b8ca086868246857c05845bdd82b678803b1f7fd00c7f19557e366c7d002c7c924b7ba00a74d00274125c7121de70d1da70d71f70b1776f199a6eb1c26e17ff6d40156d20066cb))
    (.node (.leaf 0x64c0256a102401202001201e81d0187920186cc01866701807a01813a01469c0132460120040100010092820088db00467100466500403800464c0031869fe9d09f8a049f7a069a8a039939f99889ec92f9fb92d8cb92864191b9c78e86ea8e2) (.leaf 0x24a672de766924b666647662c5c6616d265c01465900a659d5565567f65564c65564665586265200464a79364877e64705b6476406440026406865650044c967d2b964c25f78d2557002506ec24900023288821e6d321da7320f6472037831fd))))))
    (.node
    (.node
    (.node
    (.node
    (.node (.leaf 0x64464466e65105000800002101601c01400000c00264e00067667667464901a0100df66865365301200c26200800007965600200200825a00400001364064364164100001500e00000202064401023a64500c00e00003900b000020644018000) (.leaf 0x987540947549747377287287e671925a6fd1e06c700c6bd7a96ba9326ac0a46a003a69a66f67a1c86756a366f07e65f64c65aa5765887965769c65577f6470066462506452236436865c96844850044856802288d620f0040eca4c0968b6077))
    (.node (.leaf 0x126a068766700665966c6572426457356446f16430000812240140200147df00605900206c00001d00000085c09f8147407a519274e0007011e46e67b06a60946a669767a7e265824864500424101c0587cd02401c01801000a00c00a27c008) (.leaf 0x6b95656f856168c4a9c4f38564c24b7552436492276c2221b341f700018b78217cb69175ae8140a520b96d609d69109d02208086507e00407816407465c07300006f64706903c05c6d605565b05500a03cb1a03971c035bbb034ad203402c034)))
    (.node
    (.node (.leaf 0x7500005d04201400801415e00603864600860d67d36576e06604c01002a00621368e6844c903c01403000465165a7510fd02c05864400c64100801c00801e00400008501c00a65900402400400200101473a09f70e6b56b500266c6aa01c) (.leaf 0xf50000ec6450dd02c0c01760aa06007a02606e00005b90f05919905900405664704b74f04300004391303f7da028b4402400402064701d7fe01b02201604e01479201066801070100d00100d6f900c04000c00600a00400a0020092d2008))
    (.node (.leaf 0x1c00c91400a65200a29600864100303200204700001f00001100095896b6d393e0029018f18f196d8e104f8bb86f86f84d81980578c06a7750297308387231fc70f09e70a09a70a12270873e6f60126a903869221d66b64364e6bc648256645) (.leaf 0xa269e7a6d96c80f968cce9637d09248f78f77658e699b8dfcf38a0ce28978b687208086e164869a93864d5783c17a83022181d2227f9d247eca3e7d30307c924f7ba26e7a700479ed1579b07c79bab678c9617898ce78622677a7c07710f675e))))
    (.node
    (.node
    (.node (.leaf 0x40346d96676850000fd0000586fa0b403264701700e00c01300066f01804c01468500e26000808465f00007f64401425e00425e64600006d66f66002001801e00064c02300001d03400207e6c76576a10026710160060156956b0014008385) (.leaf 0x6f501403801400e0146c601209401208001025a00c0e800c2ca008642ae693dae5ae4adbaf0ab9058aad014a9f0b9a6480c9ce11098d90796e6439399198df7638cd8978a510e8938ec864ab0853abd851abc8511a084916c7fc16a7fca987b8))
    (.node (.leaf 0x510027858fb7f48f88f68f48fa8eb8e58dd68388d85a8297627628ea72a8c16cf6d76a700069b21b68e8ab64d24c64507e64156942565d1fd7201758e31210da11c85d07a69107902606c00006b6420486f402c7d60286430266ac02200c022) (.leaf 0x21a01e99201c96701c02601c89e0186cc01400201483801218a01000001002800e02400e93a00c0ce00ca7200a7fd00a69600a2ba0082b60082a800829c00828600828000869f006659006645006033002031002016001c11000b050007b2000)))
    (.node
    (.node (.leaf 0x80170006e97300ae65f22265d09404a03600c6af00601e7bb0746e105a6dc7596d00026c465d22165205500001400800e02c00420578e01072d02967904f66901a6490026482466450b36406844a964c24d00003301801000a0047c77de) (.leaf 0x1e69005168b7e467fa7b67a0086598b365370965326065189664cab564726e646bd76446843dd64c24572c1950d617881a17292113a9cc1216b21110000ad17a0aa00c09619608484207c6ef0756c10751c406c65706567804daa404c6b704b))
    (.node (.leaf 0x1868af9d588396a8469518260d68259478029767fb9e47d59ac7bc06c79517374325173c6da6d41746c80256c524c69a2396880046590082418fd11a8010fd0000c767109d00009b65b09965907900005294804e9b604200603265b031000031) (.leaf 0x7341fdc311e07671acdf118a0d018abab18800a17e783175c26174d9f16f6b21536800fd07e0f40020d07120cec1d0bd6450b900009f79109301e08071d077daf0761a807400007486d069dd806474f061d3b05268005190004ca3504a99d04a)))))
    (.node
    (.node
    (.node
    (.node (.leaf 0x9000000900024667200000301000801c00023a69667367365c64d0040dd67767768301400066267000001564700001a24268a00800a0044a900000c67565800469d25a64604a01023e68c02c65826200400465200004d00002503d67e02000c) (.leaf 0x22e65b224aa721c97e21865d15500012f7c20d90000bb9750b96d607964706369b05d1dd0599f605200004b05a04aa070488b704216c0420000407480349ab02001201002400c7e700867100601400666a00465d00403c0040340041b9000))
    (.node (.leaf 0x247050186800116880107a800a66500a27e0080160080a20000127a008872f6a272d70970978f7020526cf7696a30b46a07e868726c64624e6458706446865ed6a74a96af36564c25165d1dd652079018066000065000063699055652031) (.leaf 0x9a6997ba6984caf90e80590b76990690390378d8f284d8cd0208a87ff89f9d388fc2887c0de852c9e83f014835a08802b807f9c7a7f7b5a7f569c7eb1aa7c4abe7c20027bfb2a7bdb3d7ae05e77c1f0773c6e77224d76d2137556ce7287b5702)))
    (.node
    (.node (.leaf 0x24869a6c66892646460201216ac0316660046a200002000000079023a74571f6e507c6ab01c66723e64565b0b901e07402001c02000400c00476477d0086df73867f6e967973b6550040b900004803a01c66f0146550130967797486d4260694) (.leaf 0xaaaab2648a8e945a4b678a4601ba40b82a1abaf9e122a9d703698e6d597986597200097196f96f678923b9a906aee9050158bd1928a48a489409e88022487fb3385399684f00e81bafb7f97d87d72247c32327bea2b78375b75b7b07541b0739))
    (.node (.leaf 0x37376e87277887228917159b16e36d56e291a6d708a66a6dd66009065f66064989d4850043417671b49ad1040000e01a407800005f78505601603a02403603e01c00801c0c401a64701366b01203c01000c0102da0080940087a8006004006) (.leaf 0x7c40186ea01821e0160280166ac015020012a580109210107ab0108bc00e01100e06600c01400c68a00a67100a00900ab9100878e00865f0082f60082ec0082ac0082a200829a00802400800900668400409900464700380d002765002018002))))
    (.node
    (.node
    (.node (.leaf 0x65b66d00003526600464467900265108a64107264164c24900400801000209e66322065d00005767801b66b67200c6676756616646446f854104c0080040020067170206f26ce6ce00003765865b66a05200001f01201404001027000805b000) (.leaf 0x2348dc2358d07598cf00287483283222f82a6487db6ed7d822e7be0047bd0127af22277a07a7756a97747a9758a6375513874e208744b0d70b0026c20086bd8396bb03a6ba9cf6b926c6ad0066a78e76a609c6a697b6986f1693a9a68d841689))
    (.node (.leaf 0x626dc71b6a574c6a40ac6a00c069221d68e03466702066027064672c24166521402412118a0d601a08609c04a00003f88502c7da02c06202a07c01a03a01800401671b01165500f7a600c6a400a6a400403000204900091f91c1809150f2910) (.leaf 0xa146648ad662001662bdf6600f065f66265a65a65a64765a00c65966b65764665166b64e73364c813648d1a6479ae64764864727a64627464627264626a646d2564466c64376d6419a25c964c2577aa24d6cd23fc0822b6861d00ce17665d175)))
    (.node
    (.node (.leaf 0x7326aa81767e77416e01c1216520dd7b502821201e00601e00000b27200800a00667c0000190007e07e070675382472307871e1f870f6bb6df0886ab66e69067c66602466525c65166d24101412174d04874202601002064701126c004015000) (.leaf 0x280000260000bac271cdc1cbecc19bfdbef110bedababdbbeebd09eab6f740b29c25b268a1b07b22b06649afa000af8bdcaedc29ae909bae09b2adf71fa8b9f5a86a68a778cea5cb819fcc149de00c9cd85b9c69ba999bb09906479636d9953))
    (.node (.leaf 0x2667707e17580166ea1ca6e10106b900c6b92766ad0046980386947c468d90c66c6566679ff66566265501064901b6486a2647a156449af6416bd2216911e165b17492611266d0b90040a265209d6b708700007310d05800005600005165c041) (.leaf 0xc2f71027c700d886fc0066f30026f377e6ed7386ec1e86e67616dde056d8de96d866f6d7dd26cf23d6cdd6f6ba2766b600c6af27a6ad2786adaa96a50e869fe2469cd7068d21e688dfe68625567f64a67e87867cde267ab67679b786786f9678))))))
def dictPair (idx : Nat) : Nat :=
  (qg 0 6 (idx>>>5) dictTree>>>(24*(idx&&&31)))&&&16777215
def expandSym : Nat → Nat → List Nat → Nat × List Nat
  | 0,s,pend=>(s,pend)
  | fuel+1,s,pend =>
    if Nat.blt s 1600 then (s,pend)
    else
      let pair:=dictPair (s - 1600)
      let hi:=pair>>>12
      let lo:=pair&&&4095
      if Nat.beq hi 0 then expandSym fuel lo (0 :: pend)
      else expandSym fuel lo (hi :: pend)
structure qD where
  pend : List Nat
  rem : Nat
  bits : Nat
  scs : List (Nat × Nat)
def readSym : qD → Nat × qD
  | ⟨s :: pend,rem,bits,scs⟩ =>
    let (v,pend'):=expandSym 16 s pend
    (v,⟨pend',rem,bits,scs⟩)
  | ⟨[],c+1,w,rest⟩ =>
    let s:=w&&&4095
    let w':=w>>>12
    let (v,pend'):=expandSym 16 s []
    if Nat.beq w' 0 then (v,⟨pend',c,0,rest⟩)
    else (v,⟨pend',c,w',rest⟩)
  | ⟨[],0,_,(c+1,w) :: rest⟩ =>
    let s:=w&&&4095
    let w':=w>>>12
    let (v,pend'):=expandSym 16 s []
    if Nat.beq w' 0 then (v,⟨pend',c,0,rest⟩)
    else (v,⟨pend',c,w',rest⟩)
  | _=>(0,⟨[],0,0,[]⟩)
def kI : Nat → qD → Nat → List (Nat × Nat) × qD
  | 0,r,_=>([],r)
  | cnt+1,r,prev =>
    let (code,r1):=readSym r
    let cid:=prev+(code>>>1)
    if Nat.beq (code&&&1) 0 then
      let (rest,r2):=kI cnt r1 (cid+1)
      ((cid,1) :: rest,r2)
    else
      let (w0,r2):=readSym r1
      let (rest,r3):=kI cnt r2 (cid+1)
      ((cid,w0+2) :: rest,r3)
def wj (cyc:Bool) (zmode:Nat) (st : List ze) (brRev : List Aff) (brLen : Nat) :
    List Aff → qD → Bool × qD
  | [],r=>(true,r)
  | neg :: negs,r =>
    let (cnt,r1):=readSym r
    let (ws,r2):=kI cnt r1 0
    if wl cyc zmode st (neg :: brRev) (brLen+1) ws then
      wj cyc zmode st brRev brLen negs r2
    else (false,r2)
lemma ww {v : Nat → Int} {cyc:Bool} {zmode:Nat} {st : List ze}
    {brRev : List Aff} {brLen : Nat}
    (hv : ∀ j,0 ≤ v j) (hbase : baseOk v cyc zmode st) (hbr : qv v brRev) :
    ∀ {negs : List Aff} {r:qD},
      (wj cyc zmode st brRev brLen negs r).1=true →
      ∀ neg ∈ negs,qI 64 neg → ¬ (0 ≤ qb v neg)
  | [],_,_,_,hmem,_=>by cases hmem
  | neg :: negs,r,hok,q,hmem,hbq=>by
    unfold wj at hok
    dsimp only at hok
    by_cases hf : wl cyc zmode st (neg :: brRev) (brLen+1) (kI (readSym r).1 (readSym r).2 0).1=true
    · rw [if_pos hf] at hok
      rcases List.mem_cons.1 hmem with rfl | hrest
      · intro hnn
        have hbr' : qv v (q :: brRev):=by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨hbq,hnn⟩
          · exact hbr x hx'
        exact vS hv hbase hbr' hf
      · exact ww hv hbase hbr hok q hrest hbq
    · rw [if_neg hf] at hok;simp at hok
def wU (step : List Aff → qD → Bool × qD) :
    List (List Aff) → qD → Bool × qD
  | [],r=>(true,r)
  | b :: bs,r =>
    let (ok,r'):=step b r
    if ok then wU step bs r' else (false,r')
lemma vv {step : List Aff → qD → Bool × qD}
    {brs : List (List Aff)} {r:qD}
    (hok : (wU step brs r).1=true) {b : List Aff} (hb : b ∈ brs) :
    ∃ r_b,(step b r_b).1=true:=by
  induction brs generalizing r with
  | nil=>cases hb
  | cons y ys ih =>
    unfold wU at hok
    obtain ⟨oky,r',heq⟩ : ∃ oky r',step y r=(oky,r'):=⟨(step y r).1,(step y r).2,rfl⟩
    rw [heq] at hok;dsimp only at hok
    cases oky
    · simp at hok
    · simp only [↓reduceIte] at hok
      rcases List.mem_cons.1 hb with rfl | hrest
      · exact ⟨r,by rw [heq]⟩
      · exact ih hok hrest
def w3 (cyc:Bool) (zmode:Nat) (needNe allowFam : Bool) (st : List ze) :
    Nat → List Aff → Nat → qD → Bool × qD
  | 0,_,_,r=>(false,r)
  | fuel+1,brRev,brLen,r =>
    let (hdr,r1):=readSym r
    let kind:=hdr&&&3
    let arg:=hdr>>>2
    if Nat.beq kind 0 then
      let (ws,r2):=kI arg r1 0
      (wl cyc zmode st brRev brLen ws,r2)
    else if Nat.beq kind 1 then
      let a:=arg % 9
      let tk:=arg / 9
      let k:=tk % 9+1
      let t:=tk / 9
      let len:=st.length
      let steps:=if cyc then len else len - 1
      if Nat.blt t steps&&(Nat.beq k 9||Nat.blt a (9 - k)) then
        let s:=st.getD t ⟨1,1,0⟩
        wU (fun b rr =>
          let (brRev',brLen'):=pushBr brRev brLen b
          w3 cyc zmode needNe allowFam st fuel brRev' brLen' rr)
          (jc len t s.dm s.dx k a) r1
      else (false,r1)
    else if Nat.beq kind 2 then
      let s0:=st.getD 0 ⟨1,1,0⟩
      let s1:=st.getD 1 ⟨1,1,0⟩
      if needNe&&Nat.beq s1.dm s0.dm&&Nat.beq s1.dx s0.dx then
        let brs:=(List.range' s0.dm (s0.dx+1 - s0.dm)).map fun d =>
          [yj (zqP (vc 0 d) 1) (vc 1 d)]
        wU (fun b rr =>
          let (brRev',brLen'):=pushBr brRev brLen b
          w3 cyc zmode needNe allowFam st fuel brRev' brLen' rr) brs r1
      else (false,r1)
    else
      if allowFam&&Nat.blt arg 30 then
        wj cyc zmode st brRev brLen (zw arg) r1
      else (false,r1)
lemma wI {n:Nat} {cyc needNe allowFam : Bool}
    {zmode:Nat} {st : List ze} {cs : List qE}
    (htr : yJ n cyc zmode st cs)
    (hne : needNe=true → zmode=2 ∧ cs.getD 1 qT ≠ cs.getD 0 qT)
    (hfam_z : allowFam=true → 1 ≤ n - 2*qA (cs.getD 0 qT))
    (hbase : baseOk (yO n cs) cyc zmode st) :
    ∀ (fuel:Nat) {brRev : List Aff} {brLen : Nat} {r:qD},
      qv (yO n cs) brRev →
      (w3 cyc zmode needNe allowFam st fuel brRev brLen r).1=true →
      allowFam=true ∧ ∃ (f : Fin 6) (p : Fin 5),
        let c0:=cs.getD 0 qT
        c0=qW f p (n - 2*qA c0) (c0 2 - qn f p 2)
  | 0,_,_,_,_,hok=>by simp [w3] at hok
  | fuel+1,brRev,brLen,r,hbr,hok=>by
    unfold w3 at hok
    set hdr:=(readSym r).1
    set r1:=(readSym r).2
    set kind:=hdr&&&3
    set arg:=hdr>>>2
    dsimp only at hok
    by_cases hk0 : Nat.beq kind 0=true
    · rw [if_pos hk0] at hok
      exact (vS (uK n cs) hbase hbr hok).elim
    · rw [if_neg hk0] at hok
      by_cases hk1 : Nat.beq kind 1=true
      · rw [if_pos hk1] at hok
        set a:=arg % 9;set tk:=arg / 9;set k:=tk % 9+1;set t:=tk / 9
        by_cases hg : (Nat.blt t (if cyc then st.length else st.length - 1) &&
            (Nat.beq k 9||Nat.blt a (9 - k)))=true
        · rw [if_pos hg] at hok
          simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq] at hg
          obtain ⟨b,hb_mem,hb_val⟩:=uA htr hg.1 (by omega) (by omega) hg.2
          obtain ⟨rb,hrb⟩:=vv hok hb_mem
          exact wI htr hne hfam_z hbase fuel (pushBr_sound hbr hb_val) hrb
        · rw [if_neg hg] at hok;simp at hok
      · rw [if_neg hk1] at hok
        by_cases hk2 : Nat.beq kind 2=true
        · rw [if_pos hk2] at hok
          set s0:=st.getD 0 ⟨1,1,0⟩;set s1:=st.getD 1 ⟨1,1,0⟩
          by_cases hg : ((needNe&&Nat.beq s1.dm s0.dm)&&Nat.beq s1.dx s0.dx)=true
          · rw [if_pos hg] at hok
            simp only [Bool.and_eq_true,Nat.beq_eq] at hg
            obtain ⟨hz2,hne01⟩:=hne hg.1.1
            subst hz2
            obtain ⟨d,hd_mem,hd_val⟩:=uu htr hne01 ⟨hg.1.2,hg.2⟩
            have hb_mem : [yj (zqP (vc 0 d) 1) (vc 1 d)] ∈
                (List.range' s0.dm (s0.dx+1 - s0.dm)).map (fun d=>[yj (zqP (vc 0 d) 1) (vc 1 d)]) :=
              List.mem_map.2 ⟨d,hd_mem,rfl⟩
            obtain ⟨rb,hrb⟩:=vv hok hb_mem
            exact wI htr hne hfam_z hbase fuel (pushBr_sound hbr hd_val) hrb
          · rw [if_neg hg] at hok;simp at hok
        · rw [if_neg hk2] at hok
          by_cases hfg : (allowFam&&Nat.blt arg 30)=true
          · rw [if_pos hfg] at hok
            simp only [Bool.and_eq_true,Nat.blt_eq] at hfg
            have href:=ww (uK n cs) hbase hbr hok
            exact ⟨hfg.1,⟨arg / 5,by omega⟩,⟨arg % 5,by omega⟩,
              vX hfg.2 (hfam_z hfg.1) href⟩
          · rw [if_neg hfg] at hok;simp at hok
def yb (cyc:Bool) (zmode:Nat) (needNe allowFam : Bool)
    (st : List ze) (r:qD) : Bool × qD :=
  w3 cyc zmode needNe allowFam st 48 [] 0 r
lemma zL {n:Nat} {cyc needNe : Bool} {zmode:Nat}
    {st : List ze} {cs : List qE} {r:qD}
    (htr : yJ n cyc zmode st cs)
    (hne : needNe=true → zmode=2 ∧ cs.getD 1 qT ≠ cs.getD 0 qT)
    (hok : (yb cyc zmode needNe false st r).1=true) : False:=by
  unfold yb at hok
  have h:=wI htr hne (by intro h;simp at h) (base_sound htr) 48 (fun _ h=>by cases h) hok
  exact Bool.false_ne_true h.1
lemma uc {n:Nat} {st : List ze} {cs : List qE} {r:qD}
    (htr : yJ n true 2 st cs)
    (hne01 : cs.getD 1 qT ≠ cs.getD 0 qT)
    (hz1 : 1 ≤ n - 2*qA (cs.getD 0 qT))
    (hok : (yb true 2 true true st r).1=true) :
    ∃ (f : Fin 6) (p : Fin 5),
      let c0:=cs.getD 0 qT
      c0=qW f p (n - 2*qA c0) (c0 2 - qn f p 2):=by
  unfold yb at hok
  exact (wI htr (fun _=>⟨rfl,hne01⟩) (fun _=>hz1) (base_sound htr) 48 (fun _ h=>by cases h) hok).2
def qH {α : Type} (xs : List α) (f : α → qD → Bool × qD)
    (r:qD) : Bool × qD :=
  match xs with
  | []=>(true,r)
  | x :: xs' =>
    match f x r with
    | (false,r')=>(false,r')
    | (true,⟨pend,rem,bits,scs⟩)=>qH xs' f ⟨pend,rem,bits,scs⟩
lemma qM {α : Type} {xs : List α} {f : α → qD → Bool × qD} {r:qD}
    (hok : (qH xs f r).1=true) {x : α} (hx : x ∈ xs) :
    ∃ r_x,(f x r_x).1=true:=by
  induction xs generalizing r with
  | nil=>cases hx
  | cons y ys ih =>
    unfold qH at hok
    obtain ⟨oky,pend,rem,bits,scs,heq⟩ : ∃ oky pend rem bits scs,f y r=(oky,⟨pend,rem,bits,scs⟩) :=
      ⟨(f y r).1,(f y r).2.pend,(f y r).2.rem,(f y r).2.bits,(f y r).2.scs,rfl⟩
    rw [heq] at hok
    cases oky
    · simp at hok
    · rcases List.mem_cons.1 hx with rfl | hrest
      · exact ⟨r,by rw [heq]⟩
      · exact ih hok hrest
def AllOk {α : Type} (xs : List α) (f : α → qD → Bool × qD) : Prop :=
  ∀ x ∈ xs,∃ r,(f x r).1=true
lemma allOk_of_qH {α : Type} {xs : List α} {f : α → qD → Bool × qD} {r:qD}
    (h : (qH xs f r).1=true) : AllOk xs f :=
  fun _ hx=>qM h hx
lemma allOk_append {α : Type} {xs ys : List α} {f : α → qD → Bool × qD}
    (h1 : AllOk xs f) (h2 : AllOk ys f) : AllOk (xs ++ ys) f:=by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact h1 x h
  · exact h2 x h
lemma allOk_range' {s a b c sa : Nat} {f : Nat → qD → Bool × qD}
    (hc : c=a+b) (hsa : s+a=sa)
    (h1 : AllOk (List.range' s a) f) (h2 : AllOk (List.range' sa b) f) :
    AllOk (List.range' s c) f:=by
  subst hc hsa
  rw [← List.range'_append_1]
  exact allOk_append h1 h2
def yi : List (Nat × Nat):=[
  (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
  (2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),
  (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),
  (4,4),(4,5),(4,6),(4,7),(4,8),(4,9),
  (5,5),(5,6),(5,7),(5,8),(5,9),
  (6,6),(6,7),(6,8),(6,9),
  (7,7),(7,8),(7,9),
  (8,8),(8,9),
  (9,9)]
def qY (pt : qR (Nat × Nat)) (s:Nat) : ze :=
  let p:=qg (1,1) 6 (s / 2) pt
  ⟨p.1,p.2,if Nat.beq (s % 2) 0 then 0 else 2⟩
def qL (pt : qR (Nat × Nat)) (zp i : Nat) : ze :=
  let p:=qg (1,1) 6 i pt
  ⟨p.1,p.2,zp⟩
def kA (a b : Nat) : Nat:=if Nat.ble a b then b else a
@[simp] lemma jj (a b : Nat) : kA a b=max a b:=by
  unfold kA;simp only [Nat.ble_eq];split_ifs with h
  · exact (Nat.max_eq_right h).symm
  · exact (Nat.max_eq_left (by omega)).symm
def kE (dm0 dx0 dx1 : Nat) : Bool :=
  Nat.ble dx1 (kA (10 - dm0) dx0)
def jL (dm0 dx0 dx1 : Nat) : Bool :=
  Nat.ble (kA (10 - dm0) (dx0 - 1)) dx1&&Nat.ble dx1 (kA (10 - dm0) dx0)
def kM (i0 i1 i2 i3 i4 : Nat) : Nat:=(((i0*45+i1)*45+i2)*45+i3)*45+i4
def yc (i0 i1 i2 i3 i4 : Nat) : Bool :=
  let k0:=kM i0 i1 i2 i3 i4
  Nat.ble k0 (kM i1 i2 i3 i4 i0)&&Nat.ble k0 (kM i2 i3 i4 i0 i1) &&
    Nat.ble k0 (kM i3 i4 i0 i1 i2)&&Nat.ble k0 (kM i4 i0 i1 i2 i3)
def uF : Bool → Bool → Bool
  | true,true=>true
  | false,false=>true
  | _,_=>false
@[simp] lemma kX (a b : Bool) : uF a b=true ↔ a=b:=by
  cases a <;> cases b <;> decide
def zJ (m j : Nat) : Bool:=!Nat.beq ((m>>>j)&&&1) 0
@[simp] lemma zb (m j : Nat) : zJ m j=m.testBit j:=by
  unfold zJ Nat.testBit
  rw [Nat.and_one_is_mod,Nat.and_comm 1 (m>>>j),Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m>>>j) with h | h <;> rw [h] <;> rfl
def wL (pre bit : Bool) (refute : qD → Bool × qD) (r:qD) : Bool × qD :=
  if bit then (true,r)
  else if pre then refute r
  else (true,r)
lemma yU {pre bit : Bool} {refute : qD → Bool × qD} {r:qD}
    (hok : (wL pre bit refute r).1=true)
    (hpre : pre=true) (hno : ∀ q,(refute q).1=true → False) : bit=true:=by
  unfold wL at hok
  cases bit
  · simp only [Bool.false_eq_true,↓reduceIte,hpre] at hok
    exact (hno r hok).elim
  · rfl
def za (d N : Nat) (rows cols : qR Nat) : Bool :=
  (List.range N).all fun u =>
    (List.range N).all fun v =>
      uF (zJ (qg 0 d u rows) v) (zJ (qg 0 d v cols) u)
lemma qu {d N : Nat} {rows cols : qR Nat}
    (hok : za d N rows cols=true) {u v : Nat} (hu : u < N) (hv : v < N)
    (hb : (qg 0 d u rows).testBit v=true) :
    (qg 0 d v cols).testBit u=true:=by
  unfold za at hok
  have h1:=List.all_eq_true.1 hok u (List.mem_range.2 hu)
  have h2:=List.all_eq_true.1 h1 v (List.mem_range.2 hv)
  simp only [kX,zb] at h2
  exact h2 ▸ hb
def zP : Nat → Nat → Nat → List Nat
  | 0,_,_=>[]
  | k+1,base,m =>
    if Nat.beq m 0 then []
    else if Nat.beq (m&&&1) 0 then zP k (base+1) (m>>>1)
    else base :: zP k (base+1) (m>>>1)
lemma kw (k base : Nat) : zP k base 0=[]:=by
  cases k <;> rfl
lemma vZ : ∀ (a b base m : Nat),
    zP (a+b) base m=zP a base m ++ zP b (base+a) (m>>>a)
  | 0,b,base,m=>by simp [zP]
  | a+1,b,base,m=>by
    have hadd : a+1+b=(a+b)+1:=by omega
    conv_lhs=>rw [hadd,zP]
    conv_rhs=>rw [zP]
    by_cases hm : m=0
    · subst hm;simp [kw]
    · have hmb : Nat.beq m 0=false:=Bool.eq_false_iff.2 (fun h=>hm (by rwa [Nat.beq_eq] at h))
      simp only [hmb,Bool.false_eq_true,↓reduceIte]
      have hsh : (m>>>1)>>>a=m>>>(a+1):=by
        rw [← Nat.shiftRight_add,Nat.add_comm 1 a]
      have hbadd : base+1+a=base+(a+1):=by omega
      rw [vZ a b (base+1) (m>>>1),hbadd,hsh]
      split_ifs <;> simp
lemma j6 : ∀ {k base m j : Nat},base ≤ j → j < base+k →
    m.testBit (j - base)=true → j ∈ zP k base m
  | 0,_,_,_,hge,hlt,_=>by omega
  | k+1,base,m,j,hge,hlt,hb=>by
    unfold zP
    have hm0 : Nat.beq m 0=false:=by
      apply Bool.eq_false_iff.2;intro h;rw [Nat.beq_eq] at h
      subst h;simp at hb
    rw [hm0];simp only [Bool.false_eq_true,↓reduceIte]
    by_cases hj : j=base
    · subst hj;simp only [Nat.sub_self] at hb
      have h1 : Nat.beq (m&&&1) 0=false:=by
        rw [← zb] at hb;unfold zJ at hb
        simpa using hb
      rw [h1];exact List.mem_cons_self
    · have hsub : j - base=1+(j - (base+1)):=by omega
      rw [hsub,← Nat.testBit_shiftRight] at hb
      have hmem:=j6 (k:=k) (by omega) (by omega) hb
      split_ifs
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem
def wF : Nat → Nat → Nat → List Nat
  | 0,_,_=>[]
  | k+1,base,m =>
    if Nat.beq m 0 then []
    else if Nat.beq (m&&&1) 0 then wF k (base+1) (m>>>2)
    else base :: wF k (base+1) (m>>>2)
lemma uL : ∀ {k base m j : Nat},base ≤ j → j < base+k →
    m.testBit (2*(j - base))=true → j ∈ wF k base m
  | 0,_,_,_,hge,hlt,_=>by omega
  | k+1,base,m,j,hge,hlt,hb=>by
    unfold wF
    have hm0 : Nat.beq m 0=false:=by
      apply Bool.eq_false_iff.2;intro h;rw [Nat.beq_eq] at h
      subst h;simp at hb
    rw [hm0];simp only [Bool.false_eq_true,↓reduceIte]
    by_cases hj : j=base
    · subst hj;simp only [Nat.sub_self,Nat.mul_zero] at hb
      have h1 : Nat.beq (m&&&1) 0=false:=by
        rw [← zb] at hb;unfold zJ at hb
        simpa using hb
      rw [h1];exact List.mem_cons_self
    · have hsub : 2*(j - base)=2+2*(j - (base+1)):=by omega
      rw [hsub,← Nat.testBit_shiftRight] at hb
      have hmem:=uL (k:=k) (by omega) (by omega) hb
      split_ifs
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem
private lemma yA {k a b j : Nat} (hlt : j < k)
    (ha : a.testBit j=true) (hb : b.testBit j=true) : j ∈ zP k 0 (a&&&b):=by
  apply j6 (Nat.zero_le j) (by omega)
  rw [Nat.sub_zero,Nat.testBit_and,ha,hb];rfl
private lemma vF {k base a b j : Nat} (hge : base ≤ j) (hlt : j < base+k)
    (ha : a.testBit j=true) (hb : b.testBit j=true) : j ∈ zP k base ((a&&&b)>>>base):=by
  apply j6 hge hlt
  have hadd : base+(j - base)=j:=by omega
  rw [Nat.testBit_shiftRight,hadd,Nat.testBit_and,ha,hb];rfl
private lemma wG {k base m j : Nat} (hge : base ≤ j) (hlt : j < base+k)
    (hm : m.testBit (2*j)=true) : j ∈ wF k base (m>>>(2*base)):=by
  apply uL hge hlt
  have hadd : 2*base+2*(j - base)=2*j:=by omega
  rwa [Nat.testBit_shiftRight,hadd]
private lemma uQ {k base a b j : Nat} (hge : base ≤ j) (hlt : j < base+k)
    (ha : a.testBit (2*j)=true) (hb : b.testBit (2*j)=true) :
    j ∈ wF k base ((a&&&b)>>>(2*base)):=by
  apply wG hge hlt
  rw [Nat.testBit_and,ha,hb];rfl
def qJ (d:Nat) : Nat → Nat → Nat → qR Nat → Nat
  | 0,_,_,_=>0
  | k+1,base,m,rows =>
    if Nat.beq m 0 then 0
    else
      let rest:=qJ d k (base+1) (m>>>1) rows
      if Nat.beq (m&&&1) 0 then rest else rest|||qg 0 d base rows
lemma zO (d:Nat) : ∀ {k base m u v : Nat} {rows : qR Nat},
    base ≤ u → u < base+k → m.testBit (u - base)=true →
    (qg 0 d u rows).testBit v=true →
    (qJ d k base m rows).testBit v=true
  | 0,_,_,_,_,_,hge,hlt,_,_=>by omega
  | k+1,base,m,u,v,rows,hge,hlt,hm,hr=>by
    unfold qJ
    have hm0 : Nat.beq m 0=false:=by
      apply Bool.eq_false_iff.2;intro h;rw [Nat.beq_eq] at h
      subst h;simp at hm
    rw [hm0];simp only [Bool.false_eq_true,↓reduceIte]
    by_cases hu : u=base
    · subst hu;simp only [Nat.sub_self] at hm
      have h1 : Nat.beq (m&&&1) 0=false:=by
        rw [← zb] at hm;unfold zJ at hm
        simpa using hm
      rw [h1];simp [Nat.testBit_or,hr]
    · have hsub : u - base=1+(u - (base+1)):=by omega
      rw [hsub,← Nat.testBit_shiftRight] at hm
      have hih:=zO d (k:=k) (by omega) (by omega) hm hr
      split_ifs
      · exact hih
      · simp [Nat.testBit_or,hih]
def zn (d:Nat) : List Nat → qR Bool → qR Bool
  | [],t=>t
  | k :: ks,t=>zW (ja true d k t) fun t'=>zn d ks t'
lemma j4 {d j : Nat} {ks : List Nat} {t : qR Bool}
    (h : qg false d j (zn d ks t)=true) :
    (∃ k ∈ ks,k % 2 ^ d=j % 2 ^ d) ∨ qg false d j t=true:=by
  induction ks generalizing t with
  | nil=>exact Or.inr h
  | cons k ks ih =>
    unfold zn at h;rw [yD] at h
    rcases ih h with ⟨k',hk',heq⟩ | hbt
    · exact Or.inl ⟨k',List.mem_cons_of_mem _ hk',heq⟩
    · rw [wO] at hbt;split_ifs at hbt with heq
      · exact Or.inl ⟨k,List.mem_cons_self,heq⟩
      · exact Or.inr hbt
def uN : List Nat:=[0x400000000000004000000,0x18c30100c00c00200030000,0x11555551551555555515551,0x18c30300c00c00200030000,0x44001140150414400001,0x1cc30300c00c00300030000,0x1000000040004001,0x800800300030000,0x2200081000200000008011,0x10010000c00c00300030000,0x40004000,0x800800300030000,0x110100000004000,0x400200800800300030000,0x4040000100000004000,0x10820200800c00300030000,0x404100110410004010000,0x8820200800c00300030000,0x1044451151155455505555,0x330c0803003000c000c000,0x1044411155154454405551,0x330c0c03003000c000c000,0x1000010004000401,0x330c0c03003000c000c000,0x809000030004400811,0x220c0803003000c000c000,0x4000400,0x220c0803003000c000c000,0x10010000000401,0xc0003002000c000c000,0x10000040000001000,0x220c0803003000c000c000,0x14140110510004014001,0xe2c280b00a003c003c000,0x401010004000000001,0xc30300c00c0030003000,0x40411011054414501551,0x400200800c0030003000,0x1002002000000091,0xc20200c00c0030003000,0x1000000000400040,0x200800c0020003000,0x401010004000000100,0x80080030003000,0x50050000001400,0x40a03803800f000f000,0x4401511510014415440,0x2c280b00f003c003c000,0x401010000400000451,0x30008000c00,0x40101301540448054b,0x408030000000000c00,0x1000000000000010,0xc0003003000c000c00,0x401010000001400140,0x4000b00b003c003c00,0x1000000014001400,0x220e0a03803c00f000f000,0x1000100154015001,0x404280f00f003c003c000,0x1,0x300c00c002000300,0x40903f03fc0fec0fff,0xc0b03803c00f000f00,0x4040101b00a4000006c0,0x4200900f003c003c00,0x2c290100a0000002800,0x40a03c03c00f000f000,0xaa04681111b10014429450,0x100043c0f00f003c003c000,0x1000000000000011,0x102c030004000c00,0x40415055055415541551,0xc24280f00f003c003c00,0x401010000014000000,0x220e0a03803c00f000f000,0x404401111110154401010,0x10604000f00f003c003c000,0x401010004400000441,0xc2c280f00f003c003c00,0x1044415155154454505551,0x40001003000f000f000,0x1500000004000440,0x10604000100f003c003c000,0x44411151054414405541,0x10440001001400f000c000,0x11555555555555555555551,0x1260c0803003003c003c000,0x444401111010414405001,0x3ff3c3c0f00f003c003c000]
def uG : List Nat:=[0x15141405405005511540154,0x4004000000000000,0x4000000000040000,0x4004000000000000,0x4111504011005001140104,0x4000000000000000,0x5541114045411000140004,0x14000004000000000,0x510100e044041000140004,0x1e000000000000000,0x55c393c1af501014540004,0x8286c0aa000001000000,0x1539b1a07807ab840140004,0x28a0e02802aa800000000,0x3fb28280e00e003aabc5444,0x2aa28380a00a002aaa80100,0x2c820200c00c0030003aaae,0x2882030080080020002aaaa,0x4001004000000000000000,0x4004000000000000,0x4101000000001000040004,0x4000000000000000,0x15111104044411001140014,0x4000000000000000,0x400100c040000000040004,0xe000000000000000,0x1559792c5a4401105550015,0x8202c0a2000000000000,0x1739f1a078068b800140014,0x228a0a02802aa800000000,0x2eb38280e00a002aabc0444,0x2aa28280a00a002aaa80000,0x2c830200c0080020002aaa4,0x2882020080080020002aaaa,0x15141014005001000140014,0x4000000000000000,0x4001004004000000040004,0x14000004000000000,0x514100e004041400140004,0x1e000000000000000,0x1519392c0a6501111550014,0x8286c0a2000001000000,0x718b0a020012b840140014,0x8a0e02802aa800000000,0x2eb38380e00e0018abc5014,0x28a28380a00a002aaa80100,0x24820200800c0010003822e,0x2082030080080020002aaaa,0x15111114004401000140004,0x14004004000000000,0x4101806000000000100000,0x81e000000000000000,0x151d717c0ed541510151004,0x8280c0a8000000000000,0x5183080000108800140014,0x8a0a02802aa800000000,0x3ff38380a00e003aabd1014,0x28028280a00a002aaa80000,0x2442020080040000000022e,0x2002020080080020002aaaa,0x15555d5e555455401540154,0xa000000000000000,0x4101000000000000000000,0x8204c008000001000000,0x5101000000001840140004,0x8a0e020022a800000000,0x24000200000000100a44004,0x28008380a00a0028aa80100,0x2400020000000010001002e,0x2000030080080020002a028,0x151d717c0ed441400140004,0x80048020000001000000,0x4000000000000800000004,0x8a040200008800000000,0x3fb38380a00e003aabd4014,0x280080002008002aaa80000,0x2400000000000010000022e,0x2000000000080020002802a,0x1718301000000b800140014,0x82000000008800000000,0x24000000000000000a80004,0x2882810020000028aa80100,0x3c83000080000020001202f,0x2000010000000020002802a,0x26100000000000000bc0004,0x2800810020000008aa80100,0x20000000000000000000020,0x2000010000000000002002a,0x2c82020000000000000822e,0x20000000000000000000000]
def vm : List Nat:=[18194,18211,18225,18237,18247,19201,19227,19814,19831,19994,20009,20011,51801,78625,79137,79151,101409,129887,129992,130006,131771,131787,131801,135493,135505,136541,136543,136557,136559,136571,136573,136585,136595,136811,136841,136851,136853,139695,139711,139725,139737,139747,140683,140685,140699,140701,140713,140715,140725,140727,140735,140737,140775,140777,140791,140792,140793,140805,140807,140817,140819,140826,140827,140828,140829,141313,141315,141329,141331,141345,141495,141509,141511]
def vo : List Nat:=[18234,19212,19224,19233,19842,19854,50454,51444,51453,131250,131340,134204,134222,134259,135519,135554,135572,135609,136454,136472,136509,136544,136814,136869,136904,136922,136959,139696,139749,139786,139839,140792,140829,141406,141422,141459,141586,141602,141639]
def kn : List Nat:=[0x1a4420810100,0x1a4420810100,0x1a4420810100,0x1a4420810100,0x100020810100,0x20810100,0x420810100,0x24420810100,0xa4420810100,0x52210408080,0x52210408080,0x52210408080,0x10408080,0x408080,0x2010408080,0x2210408080,0xf6630c18180,0x9108204040,0x9108204040,0x8204040,0x108204040,0x8204040,0x331860c0c0,0x36630c18180,0x884102020,0x884000020,0x4102020,0xc306060,0x31860c0c0,0x6630c18180,0x42080010,0xc6183030,0x18c306060,0x31860c0c0,0x630c18180,0x46183020,0xc306060,0x31860c0c0,0x6630c18180,0x808304040,0x330060c0c0,0x36600c18180,0xa00000c080,0xf0000018180,0xe4420818180]
def km : List Nat:=[0x0,0x0,0x0,0x0,0xc0000000,0x198f000000,0x1b3187e0000,0x1f6630c1fe00,0x1a44208101ff,0x0,0x0,0x0,0x880000000,0x198d000000,0x5b3187e0000,0x1f6630c1fe00,0x1a44208101ff,0x0,0x0,0x8c0000000,0x998d000000,0x1b3187e0000,0x36630c1fe00,0x1244208101ff,0x0,0x8c0000000,0x198f000000,0xb3187e0000,0x6630c1de00,0x1044208101ff,0x8c0000000,0x183000000,0x12310560000,0x36630c18e00,0x1244208101cf,0x8003000000,0x10000460000,0x74020c1ce00,0x12402081018f,0x40000060000,0xa0000810e00,0x1a000081018f,0x180000010e00,0x18000001010f,0x1f]
def gB : List Nat:=[0x1a4420810100,0x1a4420810100,0x1a4420810100,0x1a4420810100,0x100020810100,0x0,0x0,0x0,0x0,0x52210408080,0x52210408080,0x52210408080,0x408080,0x0,0x0,0x0,0x0,0x9108204040,0x9108204040,0x204040,0x0,0x0,0x0,0x0,0x884102020,0x880000020,0x0,0x0,0x0,0x0,0x80010,0x0,0x0,0x0,0x0,0x4083000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe4420818180]
def kt : List Nat:=[0x1a4420810100,0x1a4420810100,0x1a4420810100,0x1a4420810100,0x1a4420810100,0x20810100,0x420810100,0x24420810100,0xa4420810100,0x52210408080,0x52210408080,0x52210408080,0x2210408080,0x408080,0x2010408080,0x2210408080,0xf6630c18180,0x9108204040,0x9108204040,0x1108204040,0x100004040,0x8204040,0x331860c0c0,0x36630c18180,0x884102020,0x4102020,0x2020,0xc306060,0x31860c0c0,0x6630c18180,0x42081010,0x846183030,0x306060,0x1860c0c0,0x630c18180,0xc6183020,0xc300000,0x318600000,0x56630c08080,0x190c304040,0x4b308200000,0x36600000000,0x1b000000000,0xf2000000000,0xf6630c18180]
def kg : List Nat:=[0x0,0x0,0x0,0x0,0xc0000000,0x98f000000,0x83187e0000,0x104630c1fe00,0x1004208101ff,0x0,0x0,0x0,0x8c0000000,0x98f000000,0x83187e0000,0x104630c1fe00,0x1004208101ff,0x0,0x0,0x8c0000000,0x998b000000,0x1b3186e0000,0x106630c1fe00,0x1044208101ff,0x0,0x8c0000000,0x988b000000,0x1b2186e0000,0x106630c1de00,0x1044208101ff,0x8c0000000,0x801000000,0x1a0105e0000,0x136430c19e00,0x1244208101df,0x8081000000,0x580004e0000,0x1f4020c1de00,0x12402081019f,0x50000060000,0x1e4000810e00,0x1a000081019f,0x194000010e00,0x18000001011f,0x1f]
def gI : List Nat:=[10861,10868,10874,10878,10879,10883,10885,10886,10887,10888,11176,11183,11189,11194,11198,11200,11201,12533,12539,12544,12548,12551,12553,12878,12886,12892,12893,12898,12899,12903,12904,12907,12908,12910,12911,12912,12913,13201,13208,13213,13214,13218,13219,13222,13223,13225,13226,13471,13478,13484,13489,13493,13695,13696,13703,13709,13714,14569,14573,14576,14578,14903,14911,14918,14924,14928,14929,14932,14933,14935,14936,14937,14938,15218,15226,15233,15238,15239,15243,15244,15247,15248,15250,15251,15488,15496,15503,15508,15509,15513,15514,15518,15713,15721,15727]
def gL : List Nat:=[15728,15734,15739,15908,15923,16053,16054,16057,16058,16061,16598,16601,16953,16954,16957,16958,16960,16961,16963,17263,17264,17268,17269,17272,17273,17276,17543,18176,27033,27037,27337,27343,27348,28694,28699,28703,28706,29053,29058,29062,29347,29355,29362,29367,29368,29372,29373,29377,29617,29625,29632,29638,29643,30036,30037,30042,30043,30047,30048,30724,30728,31083,31087,31393,31397,31398,31401,31402,31662,31663]
def gK : List Nat:=[31668,31875,31881,31882,32062,32753,32798,33108,33112,33154,33158,33161,33163,33396,33404,33411,33417,33422,33666,33674,33681,33687,33743,33891,33946,34087,34329,41954,42829,43497,43753,43754,44854,44903,45262,45572,45577,45770,45778,45785,45791,46056,46057,46191,46197,46242,46247,46928,46973,46976,47287,47333,47336,47338,47602,47648,47651,47863,47918,48308]
def gN : List Nat:=[48408,48454,54908,54929,54974,54979,55267,55282,55333,55581,55850,55896,55903,55904,55910,55911,55916,55917,57049,57053,57408,57723,57727,57967,57974,58145,58146,58153,58154,58161,58191,58192,58200,58206,58213,59078,59123,59126,59433,59437,59479,59483,59486,59752,59798,59801,59999,60000,60046,60068,60216,60217,60224,60225,60231]
def gM : List Nat:=[60262,60263,60271,60411,60412,60418,60423,65033,65048,65054,65099,65104,65392,65407,65706,67129,67169,67174,67178,67528,67822,67830,67837,67843,67848,67852,68045,68046,68061,68091,68107,68112,68113,69203,69248,69251,69253,69604,69608,69611,69613,69868,69877,69914,69923,69926,70116,70117]
def gJ : List Nat:=[70124,70125,70132,70162,70163,70171,70178,70193,70341,70342,70349,70350,70387,70388,70396,70403,70414,73806,74075,75897,75922,76161,76167,76192,76200,76207,76212,76213,76386,78271,78293,78488,78496,78683,78698,84758,84858,84862,84904,84911]
def jH : List Nat:=gI ++ (gL ++ (gK ++ (gN ++ (gM ++ gJ))))
def vG : List Nat:=[563693,563699,654803,654811,654818,654824,655118,655126,655133,655388,655396,655403,655409,655414,776571,776579,788721,788729,788991,798846,1216282,1307130,1307137,1489392,1489649]
def ku (pt : qR (Nat × Nat)) (s0 s1 : Nat) : Bool :=
  let st0:=qY pt s0;let st1:=qY pt s1
  kE st0.dm st0.dx st1.dx &&
  (!Nat.beq (s0 % 2) 1||jL st0.dm st0.dx st1.dx) &&
  !(Nat.beq (s0 % 2) 0&&Nat.beq (s1 % 2) 1&&uF (Nat.beq st0.dm 5) (Nat.beq st0.dx 5))
lemma yt {d j : Nat} {ks : List Nat} {f : Nat → qD → Bool × qD}
    (hall : ks.all (fun k=>Nat.blt k (1<<<d))=true)
    (hok : AllOk ks f)
    (hj : j < 2 ^ d)
    (href : ∀ q,(f j q).1=true → False) :
    (!qg false d j (zn d ks .empty))=true:=by
  rw [Bool.not_eq_true']
  by_cases hb : qg false d j (zn d ks .empty)=true
  · rcases j4 hb with ⟨k,hk_mem,hmod⟩ | hem
    · have hk_lt : k < 2 ^ d:=by
        have:=List.all_eq_true.1 hall k hk_mem
        simpa [Nat.blt_eq,Nat.shiftLeft_eq] using this
      rw [Nat.mod_eq_of_lt hk_lt,Nat.mod_eq_of_lt hj] at hmod
      subst hmod
      obtain ⟨q,hq⟩:=hok k hk_mem
      exact (href q hq).elim
    · rw [yM] at hem;cases hem
  · exact Bool.eq_false_iff.2 hb
lemma allOk_zP3 {k a b c base bc ab bsh sh1 m : Nat}
    {f : Nat → qD → Bool × qD}
    (hk : k=a+bc) (hbc : bc=b+c) (hab : base+a=ab)
    (hsh : a+b=sh1) (hbsh : base+sh1=bsh) (hab2 : ab+b=bsh)
    (h0 : AllOk (zP a base (m>>>0)) f)
    (h1 : AllOk (zP b ab (m>>>a)) f)
    (h2 : AllOk (zP c bsh (m>>>sh1)) f) :
    AllOk (zP k base m) f:=by
  subst hk hbc hab hsh hbsh
  rw [vZ]
  refine allOk_append (by simpa only [Nat.shiftRight_zero] using h0) ?_
  rw [vZ,hab2,← Nat.shiftRight_add]
  exact allOk_append h1 h2
def yz (pt : qR (Nat × Nat)) (row90 : qR Nat)
    (s0:Nat) (p0:qD) : Bool × qD :=
  let st0:=qY pt s0;let rm:=qg 0 7 s0 row90
  qH (List.range' 0 90) (fun s1 p1 =>
    let st1:=qY pt s1
    wL (ku pt s0 s1) (zJ rm s1)
      (fun q=>yb false 0 false false [st0,st1] q) p1) p0
def kv (pt : qR (Nat × Nat)) (k:Nat) (r:qD) : Bool × qD :=
  let s2:=k % 90;let t:=k / 90;let i1:=t % 45;let i0:=t / 45
  yb false 0 false false [qY pt (2*i0),qY pt (2*i1+1),qY pt s2] r
def kq (pt : qR (Nat × Nat)) (k:Nat) (r:qD) : Bool × qD :=
  let s4:=k % 90;let t:=k / 90;let i1:=t % 45;let i0:=t / 45
  yb false 0 false false [qY pt s4,qY pt (2*i0),qY pt (2*i1+1)] r
def vD (pt : qR (Nat × Nat)) (row90 col90 : qR Nat)
    (eo2KT o2eKT : qR Bool) (i0:Nat) (p0:qD) : Bool × qD :=
  let c2i0:=qg 0 7 (2*i0) col90
  let rev2:=qJ 7 90 0 c2i0 col90
  let rev3:=qJ 7 90 0 rev2 col90
  let rm0:=qg 0 7 (2*i0) row90
  qH (List.range' 0 45) (fun i1 p1 =>
    if zJ rm0 (2*i1+1) then
      qH (zP 90 0 (qg 0 7 (2*i1+1) row90&&&rev3)) (fun s2 p2 =>
        if !qg false 18 ((i0*45+i1)*90+s2) eo2KT then
          qH (zP 90 0 (qg 0 7 s2 row90&&&rev2)) (fun s3 p3 =>
            qH (zP 90 0 (qg 0 7 s3 row90&&&c2i0)) (fun s4 p4 =>
              if !qg false 18 ((i0*45+i1)*90+s4) o2eKT then
                yb true 0 false false
                  [qY pt (2*i0),qY pt (2*i1+1),qY pt s2,qY pt s3,qY pt s4] p4
              else (true,p4)) p3) p2
        else (true,p2)) p1
    else (true,p1)) p0
def j8 (pt : qR (Nat × Nat)) (row90 col90 : qR Nat)
    (i0:Nat) (p0:qD) : Bool × qD :=
  let c2i0:=qg 0 7 (2*i0) col90
  qH (wF (45 - i0) i0 (qg 0 7 (2*i0) row90>>>(2*i0))) (fun i1 p1 =>
    qH (wF (45 - i0) i0 (qg 0 7 (2*i1) row90>>>(2*i0))) (fun i2 p2 =>
      qH (wF (45 - i0) i0 (qg 0 7 (2*i2) row90>>>(2*i0))) (fun i3 p3 =>
        qH (wF (45 - i0) i0 ((qg 0 7 (2*i3) row90&&&c2i0)>>>(2*i0))) (fun i4 p4 =>
          if yc i0 i1 i2 i3 i4 then
            yb true 2 true false
              [qL pt 0 i0,qL pt 0 i1,qL pt 0 i2,qL pt 0 i3,qL pt 0 i4] p4
          else (true,p4)) p3) p2) p1) p0
def jk (pt : qR (Nat × Nat)) (rowP : qR Nat)
    (i0:Nat) (p0:qD) : Bool × qD :=
  let st0:=qL pt 1 i0;let rm:=qg 0 6 i0 rowP
  qH (List.range' 0 45) (fun i1 p1 =>
    let st1:=qL pt 1 i1
    wL (jL st0.dm st0.dx st1.dx) (zJ rm i1)
      (fun q=>yb false 0 false false [st0,st1] q) p1) p0
def ub (pt : qR (Nat × Nat)) (rowP incM : qR Nat)
    (i0:Nat) (p0:qD) : Bool × qD :=
  let rm:=qg 0 6 i0 rowP;let im:=qg 0 6 i0 incM
  qH (List.range' 0 45) (fun i1 p1 =>
    wL (zJ rm i1) (zJ im i1)
      (fun q=>yb false 1 false false [qL pt 1 i0,qL pt 1 i1] q) p1) p0
def j0 (pt : qR (Nat × Nat)) (rowP colP incM : qR Nat)
    (i0:Nat) (p0:qD) : Bool × qD :=
  let ci0:=qg 0 6 i0 colP
  let rev2:=qJ 6 45 0 ci0 colP
  let rev3:=qJ 6 45 0 rev2 colP
  let rev4:=qJ 6 45 0 rev3 colP
  qH (zP 45 0 (qg 0 6 i0 incM&&&rev4)) (fun i1 p1 =>
    qH (zP 45 0 (qg 0 6 i1 rowP&&&rev3)) (fun i2 p2 =>
      qH (zP 45 0 (qg 0 6 i2 rowP&&&rev2)) (fun i3 p3 =>
        qH (zP 45 0 (qg 0 6 i3 rowP&&&ci0)) (fun i4 p4 =>
          yb true 1 false false
            [qL pt 1 i0,qL pt 1 i1,qL pt 1 i2,qL pt 1 i3,qL pt 1 i4] p4) p3) p2) p1) p0
def jm (pt : qR (Nat × Nat)) (rowC : qR Nat)
    (i0:Nat) (p0:qD) : Bool × qD :=
  let st0:=qL pt 1 i0;let rm:=qg 0 6 i0 rowC
  qH (List.range' 0 45) (fun i1 p1 =>
    let st1:=qL pt 1 i1
    wL (jL st0.dm st0.dx st1.dx) (zJ rm i1)
      (fun q=>yb false 2 false false [st0,st1] q) p1) p0
def wN (pt : qR (Nat × Nat)) (k:Nat) (r:qD) : Bool × qD :=
  let i2:=k % 45;let t:=k / 45;let i1:=t % 45;let i0:=t / 45
  yb false 2 false false [qL pt 1 i0,qL pt 1 i1,qL pt 1 i2] r
def ug (pt : qR (Nat × Nat)) (k:Nat) (r:qD) : Bool × qD :=
  let i3:=k % 45;let t1:=k / 45;let i2:=t1 % 45;let t2:=t1 / 45;let i1:=t2 % 45;let i0:=t2 / 45
  yb false 2 false false [qL pt 1 i0,qL pt 1 i1,qL pt 1 i2,qL pt 1 i3] r
def zh (pt : qR (Nat × Nat)) (rowC : qR Nat)
    (ok3KT ok4KT : qR Bool) (i0 i1 rev2 ci0 i2 : Nat) (p2:qD) : Bool × qD :=
  if !qg false 17 ((i0*45+i1)*45+i2) ok3KT then
    qH (zP (45 - i0) i0 ((qg 0 6 i2 rowC&&&rev2)>>>i0)) (fun i3 p3 =>
      if !qg false 17 ((i1*45+i2)*45+i3) ok3KT &&
         !qg false 22 (((i0*45+i1)*45+i2)*45+i3) ok4KT then
        qH (zP (45 - i0) i0 ((qg 0 6 i3 rowC&&&ci0)>>>i0)) (fun i4 p4 =>
          if !qg false 17 ((i2*45+i3)*45+i4) ok3KT &&
             !qg false 17 ((i3*45+i4)*45+i0) ok3KT &&
             !qg false 17 ((i4*45+i0)*45+i1) ok3KT &&
             !qg false 22 (((i1*45+i2)*45+i3)*45+i4) ok4KT &&
             !qg false 22 (((i2*45+i3)*45+i4)*45+i0) ok4KT &&
             !qg false 22 (((i3*45+i4)*45+i0)*45+i1) ok4KT &&
             !qg false 22 (((i4*45+i0)*45+i1)*45+i2) ok4KT &&
             yc i0 i1 i2 i3 i4 &&
             !(Nat.beq i0 8&&Nat.beq i1 8&&Nat.beq i2 8&&Nat.beq i3 8&&Nat.beq i4 8) then
            yb true 2 true true
              [qL pt 1 i0,qL pt 1 i1,qL pt 1 i2,qL pt 1 i3,qL pt 1 i4] p4
          else (true,p4)) p3
      else (true,p3)) p2
  else (true,p2)
def q0 (pt : qR (Nat × Nat)) (rowC colC : qR Nat)
    (ok3KT ok4KT : qR Bool) (ij:Nat) (p1:qD) : Bool × qD :=
  let i0:=ij / 45;let i1:=ij % 45
  if Nat.ble i0 i1&&zJ (qg 0 6 i0 rowC) i1 then
    let ci0:=qg 0 6 i0 colC
    let rev2:=qJ 6 (45 - i0) i0 (ci0>>>i0) colC
    let rev3:=qJ 6 (45 - i0) i0 (rev2>>>i0) colC
    qH (zP (45 - i0) i0 ((qg 0 6 i1 rowC&&&rev3)>>>i0))
      (zh pt rowC ok3KT ok4KT i0 i1 rev2 ci0) p1
  else (true,p1)
def zg : qR (Nat × Nat):=qS 6 yi
def wk : qR Nat:=qS 7 uN
def uC : qR Nat:=qS 7 uG
def kd : qR Bool:=zn 18 vm .empty
def kk : qR Bool:=zn 18 vo .empty
def ke : qR Nat:=qS 6 kn
def gf : qR Nat:=qS 6 km
def gp : qR Nat:=qS 6 gB
def zR : qR Nat:=qS 6 kt
def qm : qR Nat:=qS 6 kg
def yQ : qR Bool:=zn 17 jH .empty
def yP : qR Bool:=zn 22 vG .empty
def q0Ok (pt : qR (Nat × Nat)) (rowC colC : qR Nat)
    (ok3KT ok4KT : qR Bool) (ij:Nat) : Prop :=
  let i0:=ij / 45;let i1:=ij % 45
  (Nat.ble i0 i1&&zJ (qg 0 6 i0 rowC) i1)=true →
    let ci0:=qg 0 6 i0 colC
    let rev2:=qJ 6 (45 - i0) i0 (ci0>>>i0) colC
    let rev3:=qJ 6 (45 - i0) i0 (rev2>>>i0) colC
    AllOk (zP (45 - i0) i0 ((qg 0 6 i1 rowC&&&rev3)>>>i0))
      (zh pt rowC ok3KT ok4KT i0 i1 rev2 ci0)
lemma q0Ok_of_qH {pt : qR (Nat × Nat)} {rowC colC : qR Nat}
    {ok3KT ok4KT : qR Bool} {xs : List Nat} {r:qD}
    (h : (qH xs (q0 pt rowC colC ok3KT ok4KT) r).1=true) :
    ∀ ij ∈ xs,q0Ok pt rowC colC ok3KT ok4KT ij:=by
  intro ij hij
  obtain ⟨r_ij,hrij⟩:=qM h hij
  unfold q0Ok
  dsimp only
  intro hg
  unfold q0 at hrij
  dsimp only at hrij
  rw [if_pos hg] at hrij
  exact allOk_of_qH hrij
lemma q0Ok_range' {pt : qR (Nat × Nat)} {rowC colC : qR Nat}
    {ok3KT ok4KT : qR Bool} {s a b c sa : Nat}
    (hc : c=a+b) (hsa : s+a=sa)
    (h1 : ∀ ij ∈ List.range' s a,q0Ok pt rowC colC ok3KT ok4KT ij)
    (h2 : ∀ ij ∈ List.range' sa b,q0Ok pt rowC colC ok3KT ok4KT ij) :
    ∀ ij ∈ List.range' s c,q0Ok pt rowC colC ok3KT ok4KT ij:=by
  subst hc hsa
  rw [← List.range'_append_1]
  intro ij hij
  rcases List.mem_append.1 hij with h | h
  · exact h1 ij h
  · exact h2 ij h
lemma q0Ok_single {pt : qR (Nat × Nat)} {rowC colC : qR Nat}
    {ok3KT ok4KT : qR Bool} {ij i0 i1 k : Nat}
    (hd0 : ij / 45=i0) (hd1 : ij % 45=i1) (hk : 45 - i0=k)
    (hsub :
      let ci0:=qg 0 6 i0 colC
      let rev2:=qJ 6 k i0 (ci0>>>i0) colC
      let rev3:=qJ 6 k i0 (rev2>>>i0) colC
      AllOk (zP k i0 ((qg 0 6 i1 rowC&&&rev3)>>>i0))
        (zh pt rowC ok3KT ok4KT i0 i1 rev2 ci0)) :
    ∀ x ∈ List.range' ij 1,q0Ok pt rowC colC ok3KT ok4KT x:=by
  intro x hx
  have hxeq : x=ij:=by simpa [List.range'] using hx
  subst hxeq
  unfold q0Ok
  dsimp only
  rw [hd0,hd1,hk]
  intro _
  exact hsub
def yYOk : Prop :=
  (za 7 90 wk uC&&vm.all (fun k=>Nat.blt k (1<<<18))&&vo.all (fun k=>Nat.blt k (1<<<18)))=true ∧
  AllOk (List.range' 0 90) (yz zg wk) ∧
  AllOk vm (kv zg) ∧
  AllOk vo (kq zg) ∧
  AllOk (List.range' 0 45) (vD zg wk uC kd kk) ∧
  AllOk (List.range' 0 45) (j8 zg wk uC)
def vnOk : Prop :=
  za 6 45 ke gf=true ∧
  AllOk (List.range' 0 45) (jk zg ke) ∧
  AllOk (List.range' 0 45) (ub zg ke gp) ∧
  AllOk (List.range' 0 45) (j0 zg ke gf gp)
def vhOk : Prop :=
  (za 6 45 zR qm&&jH.all (fun k=>Nat.blt k (1<<<17))&&vG.all (fun k=>Nat.blt k (1<<<22)))=true ∧
  AllOk (List.range' 0 45) (jm zg zR) ∧
  AllOk jH (wN zg) ∧
  AllOk vG (ug zg) ∧
  ∀ ij ∈ List.range' 0 2025,q0Ok zg zR qm yQ yP ij
def zK (dm dx : Nat) : Nat:=(dm - 1)*(20 - dm) / 2+(dx - dm)
lemma wr {dm dx : Nat} (h1 : 1 ≤ dm) (h2 : dm ≤ dx) (h3 : dx ≤ 9) :
    zK dm dx < 45 ∧ yi.getD (zK dm dx) (1,1)=(dm,dx):=by
  have hdm9 : dm ≤ 9:=le_trans h2 h3
  interval_cases dm <;> interval_cases dx <;> first | omega | decide
lemma gD {dm dx : Nat} (h1 : 1 ≤ dm) (h2 : dm ≤ dx) (h3 : dx ≤ 9) (h8 : zK dm dx=8) :
    dm=1 ∧ dx=9:=by
  have hdm9 : dm ≤ 9:=le_trans h2 h3
  unfold zK at h8
  interval_cases dm <;> interval_cases dx <;> omega
lemma ji {i:Nat} (hi : i < 45) :
    qg (1,1) 6 i (qS 6 yi)=yi.getD i (1,1) :=
  uW (1,1) (by decide : yi.length ≤ 2 ^ 6) (by omega)
def qZ (n:Nat) (s : ze) (c:qE) : Prop :=
  qO n c ∧ qf c=s.dm ∧ qV c=s.dx ∧
  s.zp ≤ 2 ∧ s.zp ≤ n - 2*qA c ∧ (s.zp=0 → n - 2*qA c=0)
def vJ (n:Nat) (c:qE) : Nat :=
  2*zK (qf c) (qV c)+(if n - 2*qA c=0 then 0 else 1)
lemma wE {n:Nat} {c:qE} (hv : qO n c) (hev : n % 2=0) :
    vJ n c < 90 ∧
    (n - 2*qA c=0 → vJ n c=2*zK (qf c) (qV c)) ∧
    (0 < n - 2*qA c → vJ n c=2*zK (qf c) (qV c)+1) ∧
    qZ n (qY (qS 6 yi) (vJ n c)) c:=by
  obtain ⟨hdm1,hdmdx,hdx9,_⟩:=qc hv
  obtain ⟨hi_lt,hi_eq⟩:=wr hdm1 hdmdx hdx9
  unfold vJ qY
  have h2n:=hv.2.1
  by_cases hz : n - 2*qA c=0
  · rw [if_pos hz]
    have hdiv : (2*zK (qf c) (qV c)+0) / 2=zK (qf c) (qV c):=by omega
    have hmod : Nat.beq ((2*zK (qf c) (qV c)+0) % 2) 0=true:=by simp
    refine ⟨by omega,fun _=>by omega,fun h=>by omega,?_⟩
    simp only [hdiv,ji hi_lt,hi_eq,hmod,↓reduceIte]
    exact ⟨hv,rfl,rfl,Nat.zero_le 2,Nat.zero_le _,fun _=>hz⟩
  · rw [if_neg hz]
    have hdiv : (2*zK (qf c) (qV c)+1) / 2=zK (qf c) (qV c):=by omega
    have hmod : Nat.beq ((2*zK (qf c) (qV c)+1) % 2) 0=false:=by
      apply Bool.eq_false_iff.2;intro h;rw [Nat.beq_eq] at h;omega
    have hz2 : 2 ≤ n - 2*qA c:=by
      generalize qA c=vs at h2n hz;omega
    refine ⟨by omega,fun h=>(hz h).elim,fun _=>rfl,?_⟩
    simp only [hdiv,ji hi_lt,hi_eq,hmod,Bool.false_eq_true,↓reduceIte]
    exact ⟨hv,rfl,rfl,le_rfl,hz2,fun h=>by cases h⟩
lemma yB {n:Nat} {c:qE} (hv : qO n c) (hz0 : n - 2*qA c=0) :
    zK (qf c) (qV c) < 45 ∧
    qZ n (qL (qS 6 yi) 0 (zK (qf c) (qV c))) c:=by
  obtain ⟨hdm1,hdmdx,hdx9,_⟩:=qc hv
  obtain ⟨hi_lt,hi_eq⟩:=wr hdm1 hdmdx hdx9
  refine ⟨hi_lt,?_⟩
  unfold qL
  rw [ji hi_lt,hi_eq]
  exact ⟨hv,rfl,rfl,Nat.zero_le 2,Nat.zero_le _,fun _=>hz0⟩
lemma zA {n:Nat} {c:qE} (hv : qO n c) (hz1 : 1 ≤ n - 2*qA c) :
    zK (qf c) (qV c) < 45 ∧
    qZ n (qL (qS 6 yi) 1 (zK (qf c) (qV c))) c:=by
  obtain ⟨hdm1,hdmdx,hdx9,_⟩:=qc hv
  obtain ⟨hi_lt,hi_eq⟩:=wr hdm1 hdmdx hdx9
  refine ⟨hi_lt,?_⟩
  unfold qL
  rw [ji hi_lt,hi_eq]
  exact ⟨hv,rfl,rfl,Nat.le_succ 1,hz1,fun h=>by cases h⟩
private lemma wq {n zmode : Nat} {s0 s1 : ze} {c0 c1 : qE}
    (hm0 : qZ n s0 c0) (hm1 : qZ n s1 c1) (hstep : c1=qB n c0)
    (hz1 : zmode=1 → (n - 2*qA c0)+2 ≤ n - 2*qA c1)
    (hz2 : zmode=2 → n - 2*qA c1=n - 2*qA c0) :
    yJ n false zmode [s0,s1] [c0,c1] where
  hlen:=rfl
  hlen2:=by simp
  hlen5:=by simp
  hvalid t ht:=by simp at ht;interval_cases t <;> simp [hm0.1,hm1.1]
  hdm t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.1,hm1.2.1]
  hdx t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.1,hm1.2.2.1]
  hzp_le t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.1,hm1.2.2.2.1]
  hzp_lb t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.2.1,hm1.2.2.2.2.1]
  hzp_zero t ht:=by
    simp at ht;interval_cases t
    · exact hm0.2.2.2.2.2
    · exact hm1.2.2.2.2.2
  hstep t ht:=by simp at ht;subst ht;simpa using hstep
  hzmode1 h:=⟨by simpa using hz1 h,fun t ht=>by
    simp at ht;have:=hz1 h;interval_cases t
    · simp
    · simp;omega⟩
  hzmode2 h t ht:=by
    simp at ht;have heq:=hz2 h;interval_cases t
    · rfl
    · exact heq
private lemma jY {n zmode : Nat} {s0 s1 s2 : ze} {c0 c1 c2 : qE}
    (hm0 : qZ n s0 c0) (hm1 : qZ n s1 c1) (hm2 : qZ n s2 c2)
    (hs01 : c1=qB n c0) (hs12 : c2=qB n c1)
    (hz1 : zmode ≠ 1)
    (hz2 : zmode=2 → n - 2*qA c1=n - 2*qA c0 ∧ n - 2*qA c2=n - 2*qA c0) :
    yJ n false zmode [s0,s1,s2] [c0,c1,c2] where
  hlen:=rfl
  hlen2:=by simp
  hlen5:=by simp
  hvalid t ht:=by simp at ht;interval_cases t <;> simp [hm0.1,hm1.1,hm2.1]
  hdm t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.1,hm1.2.1,hm2.2.1]
  hdx t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.1,hm1.2.2.1,hm2.2.2.1]
  hzp_le t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.1,hm1.2.2.2.1,hm2.2.2.2.1]
  hzp_lb t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.2.1,hm1.2.2.2.2.1,hm2.2.2.2.2.1]
  hzp_zero t ht:=by
    simp at ht;interval_cases t
    · exact hm0.2.2.2.2.2
    · exact hm1.2.2.2.2.2
    · exact hm2.2.2.2.2.2
  hstep t ht:=by simp at ht;interval_cases t <;> simpa using ‹_›
  hzmode1 h:=(hz1 h).elim
  hzmode2 h t ht:=by
    simp at ht;obtain ⟨e1,e2⟩:=hz2 h;interval_cases t
    · rfl
    · exact e1
    · exact e2
private lemma ky {n:Nat} {s0 s1 s2 s3 : ze} {c0 c1 c2 c3 : qE}
    (hm0 : qZ n s0 c0) (hm1 : qZ n s1 c1)
    (hm2 : qZ n s2 c2) (hm3 : qZ n s3 c3)
    (hs01 : c1=qB n c0) (hs12 : c2=qB n c1) (hs23 : c3=qB n c2)
    (he1 : n - 2*qA c1=n - 2*qA c0)
    (he2 : n - 2*qA c2=n - 2*qA c0)
    (he3 : n - 2*qA c3=n - 2*qA c0) :
    yJ n false 2 [s0,s1,s2,s3] [c0,c1,c2,c3] where
  hlen:=rfl
  hlen2:=by simp
  hlen5:=by simp
  hvalid t ht:=by simp at ht;interval_cases t <;> simp [hm0.1,hm1.1,hm2.1,hm3.1]
  hdm t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.1,hm1.2.1,hm2.2.1,hm3.2.1]
  hdx t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.1,hm1.2.2.1,hm2.2.2.1,hm3.2.2.1]
  hzp_le t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.1,hm1.2.2.2.1,hm2.2.2.2.1,hm3.2.2.2.1]
  hzp_lb t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.2.1,hm1.2.2.2.2.1,hm2.2.2.2.2.1,hm3.2.2.2.2.1]
  hzp_zero t ht:=by
    simp at ht;interval_cases t
    · exact hm0.2.2.2.2.2
    · exact hm1.2.2.2.2.2
    · exact hm2.2.2.2.2.2
    · exact hm3.2.2.2.2.2
  hstep t ht:=by simp at ht;interval_cases t <;> simpa using ‹_›
  hzmode1 h:=by omega
  hzmode2 _ t ht:=by
    simp at ht;interval_cases t
    · rfl
    · exact he1
    · exact he2
    · exact he3
private lemma vU {n zmode : Nat} {s0 s1 s2 s3 s4 : ze} {c0 c1 c2 c3 c4 : qE}
    (hm0 : qZ n s0 c0) (hm1 : qZ n s1 c1) (hm2 : qZ n s2 c2)
    (hm3 : qZ n s3 c3) (hm4 : qZ n s4 c4)
    (hs01 : c1=qB n c0) (hs12 : c2=qB n c1) (hs23 : c3=qB n c2)
    (hs34 : c4=qB n c3) (hs40 : c0=qB n c4)
    (hz1 : zmode=1 → (n - 2*qA c0)+2 ≤ n - 2*qA c1 ∧
      ∀ t < 5,n - 2*qA c0 ≤ n - 2*qA ([c0,c1,c2,c3,c4].getD t qT))
    (hz2 : zmode=2 → ∀ t < 5,
      n - 2*qA ([c0,c1,c2,c3,c4].getD t qT)=n - 2*qA c0) :
    yJ n true zmode [s0,s1,s2,s3,s4] [c0,c1,c2,c3,c4] where
  hlen:=rfl
  hlen2:=by simp
  hlen5:=by simp
  hvalid t ht:=by simp at ht;interval_cases t <;> simp [hm0.1,hm1.1,hm2.1,hm3.1,hm4.1]
  hdm t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.1,hm1.2.1,hm2.2.1,hm3.2.1,hm4.2.1]
  hdx t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.1,hm1.2.2.1,hm2.2.2.1,hm3.2.2.1,hm4.2.2.1]
  hzp_le t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.1,hm1.2.2.2.1,hm2.2.2.2.1,hm3.2.2.2.1,hm4.2.2.2.1]
  hzp_lb t ht:=by simp at ht;interval_cases t <;> simp [hm0.2.2.2.2.1,hm1.2.2.2.2.1,hm2.2.2.2.2.1,hm3.2.2.2.2.1,hm4.2.2.2.2.1]
  hzp_zero t ht:=by
    simp at ht;interval_cases t
    · exact hm0.2.2.2.2.2
    · exact hm1.2.2.2.2.2
    · exact hm2.2.2.2.2.2
    · exact hm3.2.2.2.2.2
    · exact hm4.2.2.2.2.2
  hstep t ht:=by simp at ht;interval_cases t <;> simpa using ‹_›
  hzmode1 h:=⟨(hz1 h).1,fun t ht=>(hz1 h).2 t (by simpa using ht)⟩
  hzmode2 h t ht:=hz2 h t (by simpa using ht)
lemma um {i0 i1 i2 i3 i4 : Nat}
    (_h0 : i0 < 45) (_h1 : i1 < 45) (_h2 : i2 < 45) (_h3 : i3 < 45) (_h4 : i4 < 45)
    (hc : yc i0 i1 i2 i3 i4=true) :
    i0 ≤ i1 ∧ i0 ≤ i2 ∧ i0 ≤ i3 ∧ i0 ≤ i4:=by
  unfold yc kM at hc
  simp only [Bool.and_eq_true,Nat.ble_eq] at hc
  omega
lemma vT (f : Nat → Nat) (hf5 : ∀ t,f (t+5)=f t) :
    ∃ r < 5,yc (f r) (f (r+1)) (f (r+2)) (f (r+3)) (f (r+4))=true:=by
  have e5 : f 5=f 0:=hf5 0
  have e6 : f 6=f 1:=hf5 1
  have e7 : f 7=f 2:=hf5 2
  have e8 : f 8=f 3:=hf5 3
  set k0:=kM (f 0) (f 1) (f 2) (f 3) (f 4)
  set k1:=kM (f 1) (f 2) (f 3) (f 4) (f 0)
  set k2:=kM (f 2) (f 3) (f 4) (f 0) (f 1)
  set k3:=kM (f 3) (f 4) (f 0) (f 1) (f 2)
  set k4:=kM (f 4) (f 0) (f 1) (f 2) (f 3)
  by_cases h0 : k0 ≤ k1 ∧ k0 ≤ k2 ∧ k0 ≤ k3 ∧ k0 ≤ k4
  · refine ⟨0,by omega,?_⟩
    simp only [yc,Bool.and_eq_true,Nat.ble_eq,Nat.zero_add];exact ⟨⟨⟨h0.1,h0.2.1⟩,h0.2.2.1⟩,h0.2.2.2⟩
  · by_cases h1 : k1 ≤ k0 ∧ k1 ≤ k2 ∧ k1 ≤ k3 ∧ k1 ≤ k4
    · refine ⟨1,by omega,?_⟩
      simp only [yc,Nat.reduceAdd,e5,Bool.and_eq_true,Nat.ble_eq];exact ⟨⟨⟨h1.2.1,h1.2.2.1⟩,h1.2.2.2⟩,h1.1⟩
    · by_cases h2 : k2 ≤ k0 ∧ k2 ≤ k1 ∧ k2 ≤ k3 ∧ k2 ≤ k4
      · refine ⟨2,by omega,?_⟩
        simp only [yc,Nat.reduceAdd,e5,e6,Bool.and_eq_true,Nat.ble_eq];exact ⟨⟨⟨h2.2.2.1,h2.2.2.2⟩,h2.1⟩,h2.2.1⟩
      · by_cases h3 : k3 ≤ k0 ∧ k3 ≤ k1 ∧ k3 ≤ k2 ∧ k3 ≤ k4
        · refine ⟨3,by omega,?_⟩
          simp only [yc,Nat.reduceAdd,e5,e6,e7,Bool.and_eq_true,Nat.ble_eq];exact ⟨⟨⟨h3.2.2.2,h3.1⟩,h3.2.1⟩,h3.2.2.1⟩
        · refine ⟨4,by omega,?_⟩
          simp only [yc,Nat.reduceAdd,e5,e6,e7,e8,Bool.and_eq_true,Nat.ble_eq]
          exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩
lemma zN {n:Nat} {c:qE} (h5 : (qB n)^[5] c=c) :
    ∀ m,(qB n)^[m] c=(qB n)^[m % 5] c:=by
  have hmul : ∀ q,(qB n)^[5*q] c=c:=by
    intro q;induction q with
    | zero=>rfl
    | succ q ih =>
      have hadd : 5*(q+1)=5+5*q:=by omega
      rw [hadd,Function.iterate_add_apply,ih,h5]
  intro m
  conv_lhs=>rw [← Nat.div_add_mod m 5]
  rw [Nat.add_comm,Function.iterate_add_apply,hmul]
lemma yl {n:Nat} {c:qE} (hc : qk n c) (r:Nat) :
    qk n ((qB n)^[r] c):=by
  obtain ⟨hv,h5,hne⟩:=hc
  refine ⟨?_,?_,?_⟩
  · intro i _
    rw [← Function.iterate_add_apply,zN h5 (i+r)]
    exact hv ((i+r) % 5) (Nat.mod_lt _ (by omega))
  · rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,h5]
  · intro heq
    apply hne
    rw [zN h5 r] at heq
    have hstep_comm : (qB n)^[5 - r % 5] (qB n ((qB n)^[r % 5] c)) =
        (qB n)^[5 - r % 5] ((qB n)^[r % 5] c):=congrArg _ heq
    rw [← Function.iterate_succ_apply,← Function.iterate_add_apply,← Function.iterate_add_apply] at hstep_comm
    have h5eq1 : 5 - r % 5+1+r % 5=1+5:=by omega
    have h5eq2 : 5 - r % 5+r % 5=5:=by omega
    rw [h5eq1,h5eq2,Function.iterate_add_apply,h5] at hstep_comm
    exact hstep_comm
lemma y6 (pt : qR (Nat × Nat)) {i:Nat} :
    qY pt (2*i)=qL pt 0 i:=by
  unfold qY qL
  have hdiv : 2*i / 2=i:=by omega
  simp [hdiv]
private lemma qt {N x : Nat} (hx : x < N) : x ∈ List.range' 0 N :=
  List.mem_range'.2 ⟨x,hx,by omega⟩
private lemma jz {n:Nat} {pt : qR (Nat × Nat)} {a b : Nat} {ca cb : qE}
    (hma : qZ n (qY pt a) ca) (hmb : qZ n (qY pt b) cb)
    (hab : cb=qB n ca) : ku pt a b=true:=by
  unfold ku
  have hvb_step : qO n (qB n ca):=hab ▸ hmb.1
  have hhi : qV cb ≤ max (10 - qf ca) (qV ca):=by
    rw [hab];exact vE hma.1 hvb_step
  have hdhi : kE (qY pt a).dm (qY pt a).dx (qY pt b).dx=true:=by
    unfold kE;rw [Nat.ble_eq,jj,← hma.2.1,← hma.2.2.1,← hmb.2.2.1];exact hhi
  have hmid : (!Nat.beq (a % 2) 1||jL (qY pt a).dm (qY pt a).dx (qY pt b).dx)=true:=by
    rw [Bool.or_eq_true]
    by_cases ha1 : a % 2=1
    · right
      have hzp2 : (qY pt a).zp=2:=by unfold qY;simp [ha1]
      have hza : 1 ≤ n - 2*qA ca:=by have:=hma.2.2.2.2.1;omega
      have hlo : max (10 - qf ca) (qV ca - 1) ≤ qV cb:=by
        rw [hab];exact yf hma.1 hvb_step hza
      unfold jL
      simp only [Bool.and_eq_true,Nat.ble_eq,jj,← hma.2.1,← hma.2.2.1,← hmb.2.2.1]
      exact ⟨hlo,hhi⟩
    · left;rw [Bool.not_eq_true'];apply Bool.eq_false_iff.2;intro h;rw [Nat.beq_eq] at h;exact ha1 h
  have hnot5 : (!(Nat.beq (a % 2) 0&&Nat.beq (b % 2) 1 &&
      uF (Nat.beq (qY pt a).dm 5) (Nat.beq (qY pt a).dx 5)))=true:=by
    rw [Bool.not_eq_true']
    by_cases hc5 : (Nat.beq (a % 2) 0&&Nat.beq (b % 2) 1 &&
        uF (Nat.beq (qY pt a).dm 5) (Nat.beq (qY pt a).dx 5))=true
    · exfalso
      simp only [Bool.and_eq_true,kX,Nat.beq_eq] at hc5
      have hzpa : (qY pt a).zp=0:=by unfold qY;simp [hc5.1.1]
      have hzpb : (qY pt b).zp=2:=by unfold qY;simp [hc5.1.2]
      have hza0 : n - 2*qA ca=0:=hma.2.2.2.2.2 hzpa
      have hzb2 : 2 ≤ n - 2*qA cb:=by have:=hmb.2.2.2.2.1;omega
      have hna : n=2*qA ca:=by have:=hma.1.2.1;generalize qA ca=va at *;omega
      have heq5 : (qf ca=5)=(qV ca=5):=propext ⟨fun h=>by
        have h' : (qY pt a).dm=5:=hma.2.1.symm.trans h
        have hb1 : Nat.beq (qY pt a).dm 5=true:=by rw [Nat.beq_eq];exact h'
        have hb2 : Nat.beq (qY pt a).dx 5=true:=(Bool.eq_iff_iff.1 hc5.2).1 hb1
        have hx' : (qY pt a).dx=5:=by rwa [Nat.beq_eq] at hb2
        exact hma.2.2.1.trans hx',fun h=>by
        have h' : (qY pt a).dx=5:=hma.2.2.1.symm.trans h
        have hb2 : Nat.beq (qY pt a).dx 5=true:=by rw [Nat.beq_eq];exact h'
        have hb1 : Nat.beq (qY pt a).dm 5=true:=(Bool.eq_iff_iff.1 hc5.2).2 hb2
        have hm' : (qY pt a).dm=5:=by rwa [Nat.beq_eq] at hb1
        exact hma.2.1.trans hm'⟩
      have hvle : qA ca ≤ qA cb:=by rw [hab];exact wb hma.1 hna heq5
      generalize qA ca=va at hna hzb2 hvle
      generalize qA cb=vb at hzb2 hvle
      omega
    · exact Bool.eq_false_iff.2 hc5
  simp [hdhi,hmid,hnot5]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L5753-L5953 (via LTS Wiki)
lemma j1 {n:Nat}
    (hok : vhOk)
    {c:qE} (hcyc : qk n c)
    (hz0 : 1 ≤ n - 2*qA c)
    (hz_const : ∀ t < 5,n - 2*qA ((qB n)^[t] c)=n - 2*qA c)
    (hcanon : yc
      (zK (qf c) (qV c))
      (zK (qf (qB n c)) (qV (qB n c)))
      (zK (qf ((qB n)^[2] c)) (qV ((qB n)^[2] c)))
      (zK (qf ((qB n)^[3] c)) (qV ((qB n)^[3] c)))
      (zK (qf ((qB n)^[4] c)) (qV ((qB n)^[4] c)))=true)
    (hnot8 : ¬ (zK (qf c) (qV c)=8 ∧
                zK (qf (qB n c)) (qV (qB n c))=8 ∧
                zK (qf ((qB n)^[2] c)) (qV ((qB n)^[2] c))=8 ∧
                zK (qf ((qB n)^[3] c)) (qV ((qB n)^[3] c))=8 ∧
                zK (qf ((qB n)^[4] c)) (qV ((qB n)^[4] c))=8)) :
    ∃ (f : Fin 6) (p : Fin 5),c=qW f p (n - 2*qA c) (c 2 - qn f p 2):=by
  obtain ⟨hg0,h1',h2',h3',h4'⟩:=hok
  simp only [Bool.and_eq_true] at hg0
  set c0:=c;set c1:=qB n c0;set c2:=qB n c1;set c3:=qB n c2;set c4:=qB n c3
  have hc2 : (qB n)^[2] c0=c2:=rfl
  have hc3 : (qB n)^[3] c0=c3:=rfl
  have hc4 : (qB n)^[4] c0=c4:=rfl
  rw [hc2,hc3,hc4] at hcanon hnot8
  have hc40 : c0=qB n c4:=by
    have:=hcyc.2.1;simpa [Function.iterate_succ_apply',c0,c1,c2,c3,c4] using this.symm
  have zc1 : n - 2*qA c1=n - 2*qA c0:=by simpa [c1] using hz_const 1 (by omega)
  have zc2 : n - 2*qA c2=n - 2*qA c0:=by simpa [hc2] using hz_const 2 (by omega)
  have zc3 : n - 2*qA c3=n - 2*qA c0:=by simpa [hc3] using hz_const 3 (by omega)
  have zc4 : n - 2*qA c4=n - 2*qA c0:=by simpa [hc4] using hz_const 4 (by omega)
  have hv0 : qO n c0:=hcyc.1 0 (by omega)
  have hv1 : qO n c1:=by simpa [c1] using hcyc.1 1 (by omega)
  have hv2 : qO n c2:=by simpa [hc2] using hcyc.1 2 (by omega)
  have hv3 : qO n c3:=by simpa [hc3] using hcyc.1 3 (by omega)
  have hv4 : qO n c4:=by simpa [hc4] using hcyc.1 4 (by omega)
  obtain ⟨hi0,hm0⟩:=zA hv0 hz0
  obtain ⟨hi1,hm1⟩:=zA hv1 (by omega)
  obtain ⟨hi2,hm2⟩:=zA hv2 (by omega)
  obtain ⟨hi3,hm3⟩:=zA hv3 (by omega)
  obtain ⟨hi4,hm4⟩:=zA hv4 (by omega)
  set i0:=zK (qf c0) (qV c0);set i1:=zK (qf c1) (qV c1)
  set i2:=zK (qf c2) (qV c2);set i3:=zK (qf c3) (qV c3)
  set i4:=zK (qf c4) (qV c4)
  obtain ⟨hle1,hle2,hle3,hle4⟩:=um hi0 hi1 hi2 hi3 hi4 hcanon
  have hadj : ∀ {ia ib : Nat} {ca cb : qE},ia < 45 → ib < 45 →
      qZ n (qL zg 1 ia) ca → qZ n (qL zg 1 ib) cb →
      cb=qB n ca → n - 2*qA cb=n - 2*qA ca →
      (qg 0 6 ia zR).testBit ib=true:=by
    intro ia ib ca cb hia hib hma hmb hab heqz
    obtain ⟨ra,hra⟩:=h1' ia (qt hia)
    unfold jm at hra
    obtain ⟨rb,hrb⟩:=qM hra (qt hib)
    have hpre : jL (qL zg 1 ia).dm (qL zg 1 ia).dx (qL zg 1 ib).dx=true:=by
      unfold jL
      simp only [Bool.and_eq_true,Nat.ble_eq,jj,← hma.2.1,← hma.2.2.1,← hmb.2.2.1]
      have hvb_step : qO n (qB n ca):=hab ▸ hmb.1
      rw [hab];exact ⟨yf hma.1 hvb_step hma.2.2.2.2.1,vE hma.1 hvb_step⟩
    have ht:=yU hrb hpre fun q hrc =>
      zL (wq hma hmb hab (by omega) (fun _=>heqz)) (by intro h;simp at h) hrc
    rwa [zb] at ht
  have e01:=hadj hi0 hi1 hm0 hm1 rfl zc1
  have e12:=hadj hi1 hi2 hm1 hm2 rfl (by omega)
  have e23:=hadj hi2 hi3 hm2 hm3 rfl (by omega)
  have e34:=hadj hi3 hi4 hm3 hm4 rfl (by omega)
  have e40:=hadj hi4 hi0 hm4 hm0 hc40 (by omega)
  have c40:=qu hg0.1.1 hi4 hi0 e40
  have c34:=qu hg0.1.1 hi3 hi4 e34
  have c23:=qu hg0.1.1 hi2 hi3 e23
  set ci0:=qg 0 6 i0 qm
  set rev2:=qJ 6 (45 - i0) i0 (ci0>>>i0) qm
  set rev3:=qJ 6 (45 - i0) i0 (rev2>>>i0) qm
  have sh1 : ∀ {m j : Nat},i0 ≤ j → m.testBit j=true → (m>>>i0).testBit (j - i0)=true:=by
    intro m j hle hb;rw [Nat.testBit_shiftRight];have : i0+(j - i0)=j:=by omega
    rwa [this]
  have hr2 : rev2.testBit i3=true:=zO 6 hle4 (by omega) (sh1 hle4 c40) c34
  have hr3 : rev3.testBit i2=true:=zO 6 hle3 (by omega) (sh1 hle3 hr2) c23
  have hnok3 : ∀ {ia ib ic : Nat} {ca cb cc : qE},ia < 45 → ib < 45 → ic < 45 →
      qZ n (qL zg 1 ia) ca → qZ n (qL zg 1 ib) cb → qZ n (qL zg 1 ic) cc →
      cb=qB n ca → cc=qB n cb →
      n - 2*qA cb=n - 2*qA ca → n - 2*qA cc=n - 2*qA ca →
      (!qg false 17 ((ia*45+ib)*45+ic) yQ)=true:=by
    intro ia ib ic ca cb cc hia hib hic hma hmb hmc hab hbc zab zac
    apply yt hg0.1.2 h2' (by omega)
    intro q hrc;unfold wN at hrc
    have d0 : ((ia*45+ib)*45+ic) % 45=ic:=by omega
    have d1 : (((ia*45+ib)*45+ic) / 45) % 45=ib:=by omega
    have d2 : (((ia*45+ib)*45+ic) / 45) / 45=ia:=by omega
    simp only [d0,d1,d2] at hrc
    exact zL (jY hma hmb hmc hab hbc (by omega) (fun _=>⟨zab,zac⟩))
      (by intro h;simp at h) hrc
  have hnok4 : ∀ {ia ib ic id : Nat} {ca cb cc cd : qE},ia < 45 → ib < 45 → ic < 45 → id < 45 →
      qZ n (qL zg 1 ia) ca → qZ n (qL zg 1 ib) cb →
      qZ n (qL zg 1 ic) cc → qZ n (qL zg 1 id) cd →
      cb=qB n ca → cc=qB n cb → cd=qB n cc →
      n - 2*qA cb=n - 2*qA ca →
      n - 2*qA cc=n - 2*qA ca →
      n - 2*qA cd=n - 2*qA ca →
      (!qg false 22 (((ia*45+ib)*45+ic)*45+id) yP)=true:=by
    intro ia ib ic id ca cb cc cd hia hib hic hid hma hmb hmc hmd hab hbc hcd zab zac zad
    apply yt hg0.2 h3' (by omega)
    intro q hrc;unfold ug at hrc
    have d0 : (((ia*45+ib)*45+ic)*45+id) % 45=id:=by omega
    have d1 : ((((ia*45+ib)*45+ic)*45+id) / 45) % 45=ic:=by omega
    have d2 : (((((ia*45+ib)*45+ic)*45+id) / 45) / 45) % 45=ib:=by omega
    have d3 : (((((ia*45+ib)*45+ic)*45+id) / 45) / 45) / 45=ia:=by omega
    simp only [d0,d1,d2,d3] at hrc
    exact zL (ky hma hmb hmc hmd hab hbc hcd zab zac zad)
      (by intro h;simp at h) hrc
  have t012:=hnok3 hi0 hi1 hi2 hm0 hm1 hm2 rfl rfl zc1 zc2
  have t123:=hnok3 hi1 hi2 hi3 hm1 hm2 hm3 rfl rfl (by omega) (by omega)
  have t234:=hnok3 hi2 hi3 hi4 hm2 hm3 hm4 rfl rfl (by omega) (by omega)
  have t340:=hnok3 hi3 hi4 hi0 hm3 hm4 hm0 rfl hc40 (by omega) (by omega)
  have t401:=hnok3 hi4 hi0 hi1 hm4 hm0 hm1 hc40 rfl (by omega) (by omega)
  have q0123:=hnok4 hi0 hi1 hi2 hi3 hm0 hm1 hm2 hm3 rfl rfl rfl zc1 zc2 zc3
  have q1234:=hnok4 hi1 hi2 hi3 hi4 hm1 hm2 hm3 hm4 rfl rfl rfl (by omega) (by omega) (by omega)
  have q2340:=hnok4 hi2 hi3 hi4 hi0 hm2 hm3 hm4 hm0 rfl rfl hc40 (by omega) (by omega) (by omega)
  have q3401:=hnok4 hi3 hi4 hi0 hi1 hm3 hm4 hm0 hm1 rfl hc40 rfl (by omega) (by omega) (by omega)
  have q4012:=hnok4 hi4 hi0 hi1 hi2 hm4 hm0 hm1 hm2 hc40 rfl rfl (by omega) (by omega) (by omega)
  have hqij:=h4' (i0*45+i1) (qt (x:=i0*45+i1) (by omega))
  unfold q0Ok at hqij
  have dij0 : (i0*45+i1) / 45=i0:=by omega
  have dij1 : (i0*45+i1) % 45=i1:=by omega
  simp only [dij0,dij1] at hqij
  have hg_ij : (Nat.ble i0 i1&&zJ (qg 0 6 i0 zR) i1)=true:=by
    rw [Bool.and_eq_true,Nat.ble_eq,zb];exact ⟨hle1,e01⟩
  have hsub:=hqij hg_ij
  obtain ⟨p_2,hp2⟩:=hsub i2 (vF hle2 (by omega) e12 hr3)
  unfold zh at hp2
  rw [if_pos t012] at hp2
  obtain ⟨p_3,hp3⟩:=qM hp2 (vF hle3 (by omega) e23 hr2)
  rw [if_pos (by rw [Bool.and_eq_true];exact ⟨t123,q0123⟩)] at hp3
  obtain ⟨p_4,hp4⟩:=qM hp3 (vF hle4 (by omega) e34 c40)
  have hnot8_b : (!(Nat.beq i0 8&&Nat.beq i1 8&&Nat.beq i2 8&&Nat.beq i3 8&&Nat.beq i4 8))=true:=by
    rw [Bool.not_eq_true']
    by_cases h8b : (Nat.beq i0 8&&Nat.beq i1 8&&Nat.beq i2 8&&Nat.beq i3 8&&Nat.beq i4 8)=true
    · simp only [Bool.and_eq_true,Nat.beq_eq] at h8b
      exact (hnot8 ⟨h8b.1.1.1.1,h8b.1.1.1.2,h8b.1.1.2,h8b.1.2,h8b.2⟩).elim
    · exact Bool.eq_false_iff.2 h8b
  have hguard : (!qg false 17 ((i2*45+i3)*45+i4) yQ &&
      !qg false 17 ((i3*45+i4)*45+i0) yQ &&
      !qg false 17 ((i4*45+i0)*45+i1) yQ &&
      !qg false 22 (((i1*45+i2)*45+i3)*45+i4) yP &&
      !qg false 22 (((i2*45+i3)*45+i4)*45+i0) yP &&
      !qg false 22 (((i3*45+i4)*45+i0)*45+i1) yP &&
      !qg false 22 (((i4*45+i0)*45+i1)*45+i2) yP &&
      yc i0 i1 i2 i3 i4 &&
      !(Nat.beq i0 8&&Nat.beq i1 8&&Nat.beq i2 8&&Nat.beq i3 8&&Nat.beq i4 8))=true:=by
    simp [t234,t340,t401,q1234,q2340,q3401,q4012,hcanon,hnot8_b]
  rw [if_pos hguard] at hp4
  have htr5 : yJ n true 2
      [qL zg 1 i0,qL zg 1 i1,qL zg 1 i2,qL zg 1 i3,qL zg 1 i4]
      [c0,c1,c2,c3,c4] :=
    vU hm0 hm1 hm2 hm3 hm4 rfl rfl rfl rfl hc40 (by omega)
      (fun _ t ht=>by interval_cases t <;> simp [zc1,zc2,zc3,zc4])
  exact uc htr5 hcyc.2.2 hz0 hp4
lemma jE (z : Nat → Nat) (hz5 : ∀ t,z (t+5)=z t)
    (hex0 : ∃ t < 5,z t=0) (hexp : ∃ t < 5,0 < z t) :
    ∃ r < 5,z r=0 ∧ 0 < z (r+1):=by
  have e5 : z 5=z 0:=hz5 0
  obtain ⟨t0,ht0,h0⟩:=hex0
  obtain ⟨t1,ht1,hp⟩:=hexp
  have ha0 : z 0=0 ∨ z 1=0 ∨ z 2=0 ∨ z 3=0 ∨ z 4=0:=by
    interval_cases t0 <;> omega
  have hap : 0 < z 0 ∨ 0 < z 1 ∨ 0 < z 2 ∨ 0 < z 3 ∨ 0 < z 4:=by
    interval_cases t1 <;> omega
  by_cases c0 : z 0=0 ∧ 0 < z 1
  · exact ⟨0,by omega,c0⟩
  · by_cases c1 : z 1=0 ∧ 0 < z 2
    · exact ⟨1,by omega,c1⟩
    · by_cases c2 : z 2=0 ∧ 0 < z 3
      · exact ⟨2,by omega,c2⟩
      · by_cases c3 : z 3=0 ∧ 0 < z 4
        · exact ⟨3,by omega,c3⟩
        · by_cases c4 : z 4=0 ∧ 0 < z 5
          · exact ⟨4,by omega,c4⟩
          · omega
lemma j5 (z : Nat → Nat) (hz5 : ∀ t,z (t+5)=z t)
    (hne : ¬ (∀ t < 5,z t=z 0)) :
    ∃ r < 5,(∀ t < 5,z r ≤ z t) ∧ z r < z (r+1):=by
  have e5 : z 5=z 0:=hz5 0
  by_cases c0 : z 0 < z 1 ∧ z 0 ≤ z 2 ∧ z 0 ≤ z 3 ∧ z 0 ≤ z 4
  · exact ⟨0,by omega,fun t ht=>by interval_cases t <;> omega,c0.1⟩
  · by_cases c1 : z 1 ≤ z 0 ∧ z 1 < z 2 ∧ z 1 ≤ z 3 ∧ z 1 ≤ z 4
    · exact ⟨1,by omega,fun t ht=>by interval_cases t <;> omega,c1.2.1⟩
    · by_cases c2 : z 2 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 2 < z 3 ∧ z 2 ≤ z 4
      · exact ⟨2,by omega,fun t ht=>by interval_cases t <;> omega,c2.2.2.1⟩
      · by_cases c3 : z 3 ≤ z 0 ∧ z 3 ≤ z 1 ∧ z 3 ≤ z 2 ∧ z 3 < z 4
        · exact ⟨3,by omega,fun t ht=>by interval_cases t <;> omega,c3.2.2.2⟩
        · by_cases c4 : z 4 < z 0 ∧ z 4 ≤ z 1 ∧ z 4 ≤ z 2 ∧ z 4 ≤ z 3
          · exact ⟨4,by omega,fun t ht=>by interval_cases t <;> omega,by change z 4 < z 5;omega⟩
          · exfalso
            apply hne
            intro t ht
            interval_cases t <;> omega
private lemma yC (f : qE → qE) (a b : Nat) (x:qE) :
    f^[a] (f^[b] x)=f^[b+a] x:=by
  rw [Nat.add_comm b a,Function.iterate_add_apply]
private lemma uH {n:Nat} {c:qE} (h5 : (qB n)^[5] c=c) (t:Nat) :
    (qB n)^[t+5] c=(qB n)^[t] c:=by
  rw [zN h5 (t+5),Nat.add_mod_right,← zN h5 t]
lemma w7

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L5956-L5961 (via LTS Wiki)
    (hs4 : vhOk)
    (h19 : ∀ (m:Nat) (d:qE),qk m d →
      1 ≤ m - 2*qA d →
      (∀ i < 5,qA ((qB m)^[i] d)=qA d) →
      (∀ i < 5,qf ((qB m)^[i] d)=1 ∧ qV ((qB m)^[i] d)=9) → False)
    {n:Nat} {c:qE} (hcyc : qk n c) {k : ℕ} (hk : 1 ≤ k)
    (hpad : ∀ i < 5, n - 2*qA ((qB n)^[i] c) = k) :

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L5962-L5971 (via LTS Wiki)
    ∃ r < 5,∃ (f : Fin 6) (p : Fin 5),
      let cr:=(qB n)^[r] c
      1 ≤ n - 2*qA cr ∧
      cr=qW f p (n - 2*qA cr) (cr 2 - qn f p 2):=by
  set z : Nat → Nat:=fun t=>n - 2*qA ((qB n)^[t] c)
  have hz5 : ∀ t,z (t+5)=z t:=by
    intro t;dsimp only [z];rw [uH hcyc.2.1 t]
  set idxAt : Nat → Nat:=fun t=>zK (qf ((qB n)^[t] c)) (qV ((qB n)^[t] c))
  have hidx5 : ∀ t,idxAt (t+5)=idxAt t:=by
    intro t;dsimp only [idxAt];rw [uH hcyc.2.1 t]

  have hz_pos : ∀ t < 5,1 ≤ z t := fun t ht => le_trans hk (hpad t ht).ge
  have hconst : ∀ t < 5,z t = z 0 := fun t ht => (hpad t ht).trans (hpad 0 (by decide)).symm
  obtain ⟨r,hr5,hcan⟩:=vT idxAt hidx5
  have hcycr:=yl hcyc r
  have e1 : qB n ((qB n)^[r] c)=(qB n)^[r+1] c:=yC (qB n) 1 r c
  have e2 : (qB n)^[2] ((qB n)^[r] c)=(qB n)^[r+2] c:=yC (qB n) 2 r c
  have e3 : (qB n)^[3] ((qB n)^[r] c)=(qB n)^[r+3] c:=yC (qB n) 3 r c
  have e4 : (qB n)^[4] ((qB n)^[r] c)=(qB n)^[r+4] c:=yC (qB n) 4 r c
  by_cases hall8 : idxAt r=8 ∧ idxAt (r+1)=8 ∧ idxAt (r+2)=8 ∧ idxAt (r+3)=8 ∧ idxAt (r+4)=8
  · exfalso
    have hz0_r : 1 ≤ n - 2*qA ((qB n)^[r] c):=hz_pos r hr5
    have hsum_r : ∀ i < 5,qA ((qB n)^[i] ((qB n)^[r] c))=qA ((qB n)^[r] c):=by
      intro i hi
      have hvi:=(hcycr.1 i hi).2.1
      have hvr:=(hcyc.1 r hr5).2.1
      rw [← Function.iterate_add_apply,zN hcyc.2.1] at hvi ⊢
      have hc1:=hconst ((i+r) % 5) (Nat.mod_lt _ (by omega))
      have hc2:=hconst r hr5
      dsimp [z] at hc1 hc2
      generalize qA ((qB n)^[(i+r) % 5] c)=vi at hc1 hvi ⊢
      generalize qA ((qB n)^[r] c)=vr at hc2 hvr ⊢
      generalize qA ((qB n)^[0] c)=v0 at hc1 hc2
      omega
    apply h19 n ((qB n)^[r] c) hcycr hz0_r hsum_r
    intro i hi
    have hvi:=hcycr.1 i hi
    obtain ⟨hdm1,hdmdx,hdx9,_⟩:=qc hvi
    have hi8 : zK (qf ((qB n)^[i] ((qB n)^[r] c))) (qV ((qB n)^[i] ((qB n)^[r] c)))=8:=by
      interval_cases i
      · exact hall8.1
      · change zK (qf (qB n ((qB n)^[r] c))) (qV (qB n ((qB n)^[r] c)))=8
        rw [e1];exact hall8.2.1
      · rw [e2];exact hall8.2.2.1
      · rw [e3];exact hall8.2.2.2.1
      · rw [e4];exact hall8.2.2.2.2
    exact gD hdm1 hdmdx hdx9 hi8
  · have hz0_r : 1 ≤ n - 2*qA ((qB n)^[r] c):=hz_pos r hr5
    have hz_const_r : ∀ t < 5,n - 2*qA ((qB n)^[t] ((qB n)^[r] c)) =
        n - 2*qA ((qB n)^[r] c):=by
      intro t _
      rw [← Function.iterate_add_apply,zN hcyc.2.1]
      have h1:=hconst ((t+r) % 5) (Nat.mod_lt _ (by omega))
      have h2:=hconst r hr5
      dsimp [z] at h1 h2;omega
    obtain ⟨f,p,hfp⟩:=j1 hs4 hcycr hz0_r hz_const_r
      (by rw [e1,e2,e3,e4];exact hcan)
      (by rw [e1,e2,e3,e4];exact hall8)
    exact ⟨r,hr5,f,p,hz0_r,hfp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L6187-L6376 (via LTS Wiki)
private lemma gn : (za 6 45 zR qm&&jH.all (fun k=>Nat.blt k (1<<<17))&&vG.all (fun k=>Nat.blt k (1<<<22)))=true:=by decide +kernel
private def d_bU : List (Nat × Nat):=[
 (64,0x6896992596f001a652949239845666c950197f30156e403571b055be67b1d7ed7ed7ed7e64721d69c96c00021d69c65a025730bea90089fbf8662c0c25e6fd25588a69922f6617e221e641772a6f2516f0012652948231845666bd5d560319e7),(64,0x25588a69922f6617e222000003c6440056d52516f00128a5000231845666bd5d5603178c670cac01c670cac76b6bf0106d49c5811a87170d5d66517e0a2cb66c100a19a8ef03e6ca6ee662d6a78d69bd6a2666fd25d88a699237661c5521caac),(64,0x21d69c65a02573000a1960908e085eba5d1690089f264651662d6a2626fd75722567c6447e2b1d2577bad2b69b2577babf523d845666c0a0156de6c40358d805587d0116a5ce4ba50fd9e70009f5a4201c665bea90089fbf8662c0c25e6fd),(64,0xca00c17e84164419a0ca00c7110990dd9d1703188b20703bca09900e815230d4978125b00c0b9bcc21cdcdc507672348e0010821da425e6fde2666222766b7a9aa8a0f2686ae9e900221688000a652011807d19715d7ed7ed7e64721d69c96c),(64,0x79004cb9a439bc670cac76b6df6cf73a00c8de17a8b700a6d48bac1a03e6cab1dc0c6ee69bc0c2626fd25967fd3a65521ba6c02364402c18c0a26ac6d40046992556f0a6999c23782a7f3019bd5aed811bdf6d776722c8e06441960ca67919a),(64,0x6477eb014647261666c4605509986700493300c7e70b9bccd2e2476477eb85e85f2800040550187672409d700e78125f00c07500e76718e0d600cd370999ee00622abda01401867164724965e011644018b5805500e671647197d186f000c671),
 (64,0x666e0465fbd91800aac0200469924d6f0867099000b3a691bb9d7ed7ea4f0100d6010170c3017a012088bdac8f17e012088bda6ca659182012088bda6cacb9a43a4faf80dd16ec300fd194d669d126c69823c8046441ac0c2c4b22604c64923d),(64,0x816028c8472b1986f2b0902826ed9e23382abd5929680031715cb5cf7076ace18e0100768946521a40807ff03685e6591a8b860060366ca78d6622537baac769b2537bad2b23b82ac950157f303587d0556910759bcb7b9f3ad32477baa7a251),(64,0x652ad509d006190cf29492259c10236790186d680564d079cac01c670cac97fc577ac9c5b7b9f3ad32477baa7a25188a74118ed4b7412746b684772b18c00607a64666a9e20348676fcb3a691bb9a33bea9f37b26b3c0c25e6fd255666e04795),(64,0xbad25e6fde261960ce64923382a00a23200494f01278d6622617bad2d24582a0146710110106710310086717f3d440550598079bcd85196bad65219abad65919ebadcb9a439bc7aa18a0cec7982a00a1900ceb5b1900ce6641940808946c3010),(64,0x9337ad933d58191000089a6c0216797026c400cc099e9d176a509900022782a65b0117aa66221b69c65a0256790241788417d19337ad933d5821b69c65a0256797666c400cc099e9d176a509900022782a65b011c32d85b59cf70bc0146a419a),(64,0x1860886f5004741e190bd010a7a1a1a6d65a02567902c26ad9eb3ad560b971581118a7e1080aac8ca18e7e1b8603e6d8b1dc0c6eeb3a907c6790b19c080cb668d00ac1a03e6cab1dc0c6eeb3a907c6790b7aa6621856b3089cac0281788417d1),
 (64,0x19fab86f0c45055004e0873c9e9807d1971501009079503e020a87a870189b89aaa87170d5d68d7e488a6cb1860a864103e85e6cbc840bd7e764c18d8f30738376436576550216790347826fc22b82a8bda28a33174d5d6c18a788a26e698012),(64,0x888942686fd25366600a6f309de3c949c2e66d75dc2a68d00a1880d6b5b1880d666418c0888942686fd25366600a6f309de3c949c2e90bd85b59cf70bc85e6a91976d277f65796c0048d91a600a08477227c65126976d25864503100e671647),(64,0x18c00a08a03ec506a925776dc100046a9ae966d099c21b0618e0808000061820d67ad1820d686123200694f01c6a926576d01a7f1012652647193d186f00108a50046ee25176d006a266d60bd66d099000c2a68d00a1880d6b5b1880d666418c),(64,0x96fbb366007f64365796c7d8b0464781976b6df64407f693b06c32c32c32c32b22b3108b693a42028c32c32c32c32d9119009000c8530087c825776de3cc42d99d912220080366bb7c825776de3cc42d9976966ba42024c32c32cce21dcac768),(64,0x5578c194d666657e488a78a190b2078ab58099a690041920d67ad00eaf90b900c81519407a01a0066c601c78299cca38bd715a33b5918a0080c4014bcc1920887761a008004c7ad18e0d600c821da46ee21770e81901880789165b6fc763819),(64,0x76dd560b965b6fc76381996fbb301881118a7e1080aac8ca18e7e1b869aabcc2289d422403464969be1d0086ee25573c6710350068a0002ba505578c19c080cb668d006b378432289d422403464969be1d0086ee25573c6710350068a0002ba5),
 (64,0x6ba76381996fc559b89aacb5cb5170a2776c88f68d7e488a6cb1860a876c0346ca6cbc840bd7e700418cdc20066c601c7826fcca38bda28a33174a2776c88f6c18a788a26e6980121860886f5004741e190bd01081522c65402801426ad9e251),(64,0x8de76400c034660c2dc2dc2dc2d76381996fbb3018b7b0009a5ad32477baa7a25188a74118ed4b7412746b684700469918ddc26900126440288676fc9f4659bb99e8ae0c2d76381996fbb3018d3c07fc5aa2e75876381996f018db7cb59d3034),(61,0x8d48230746badcf6ba0976e8d36011644c3f0976e8d360116440289e8ae0c2dc2dc2d76381996fbb301876404267a2156e8d3600301e6c6a63a98020a28000087b6dd3601164402c9e8ae0c2dc2dc2d76381996fbb37d3c5776400c)
]
private lemma bU : (qH (List.range' 0 45) (jm zg zR) ⟨[],0,0,d_bU⟩).1=true:=by decide +kernel
private def d_go : List (Nat × Nat):=[
 (64,0x128436c40798670b973d75d190858783b76747ccf99481f81f81f8fd00a10e024058ab202cb489947478fd000125b3869383e034b48994747c8375024967fca220f755655a8866b83e771bb002400aaee80e0287c9a88d61190858bc074781f),(64,0x114b7c7257666c200e65294981a8e8be67b1000a45d1eca0b3280566d75da45d1eca0b32cbcc24191a9700a1160620906b003601c711690116c9105201c84700400c1160868730527680060041160f47d5034658004116cc26ca2706ae6cb0bd),(64,0x868730527687ad1160f47d5dca01669011005a0989e57ae2766ae7210bd01865200c6c4079238c7266e16c0a06f512173d75d190858783b7681fbbf028bbf028112a5d01807666a72202c665b3d020260690118954888114b7c66a98302c00c),(64,0x1807666a72202cb1b1208857eead21188b27bd93ab2c0796d3099228c721180000d88b1121c83a45d1eca0b32cbcc83a45d1eca0b32cbcc8375024967f83d9c6191a9700a1160620906b003601c71100a69011005a0066bf052bcbd4d012116),(64,0x83e034b48d137b1c83c89120c1802000ab1d2517ba6c200c20e880b2c0359ee055647117c2b03012190b74711cc180206a5120c187ae7c86622517ba6c2006214880b2c0350087f1be51140000dc8b112174781fbbf028747bbf028747118a5d),(64,0x245e06e02e17df7841c8717bdee9c20247c9bc90a39de64c17b0000c98db6dcc70d1319d81f81f81f8fd00411802005806cdad04c02883510eb7cd0100c815116b7c72502473d09911802005806cdad04c0246d60bd7b17478fd000125b38693),
 (64,0x69f94c20100e2606721fd7e112806ec4105a94b1968f500426095c00a1988011210101140200c665f0567ae118bbf03026ad9e81ac70806a28b4968d11a9bd0286a411eb9ca01806a28c24a487eec22a48c0da4877118893bbc074781fc83750),(64,0x7eec22a48c0da4877118893bbc081f81f01c77d73972502cb4968d11a9bd02892511895400a22200e04c69226067200a27ebcd22805a69a94c01627ebcd14407684972202803e6ee25168e03c9e601427e69f2900081e101a2606721dd00827e),(64,0x81f81f01c77d739be1030747120c96a026a5120b9c6f3124b9c7bd93ab2c0790089876c10b910e00805601407666a80e030121747120c96a026a5120b9c6f3124b9c7bd93ab2c0790089876c10b91180000d88b1121c8375024967f83d9c6a48),(64,0xa346b3c8c13fd3180a02379403065ec8c13fd3167a02b7947eeb6323c7722946b601c7410266c20790266f315502465200e74100e01200025b00c0310102646987410187f1006218880010652011e3c1750086520752128c61140000dc8b1121),(64,0x99e6626670022686720021b080101601011a0ec0000420106ba1b08012866b61211dd23eabb19d0108156c286705500620e880929df878c747122cb30066bd12000488280e02400a65212ac9d0082606fd25b67fa4e2516f6020268c981c7743),(64,0x12bb38b987716f3124b9c7bd93ab2c0790089876c10b900011973379a07769383e038121c8311dc2b02c665120c9d226c9f25166600219e8101a69c019e810d9b2476f601a6ee00778112b07267065704079402800200421ca2201474f19fab8),
 (64,0x94d25c69f6c31bd00424e6721b90021920d26496be11d000720091a8b0300001928012686b612100020f96673415581f81f120c96a026a5120b9c6f3124b9c7bd93ab2c0790089876c10b910e00805601407666a80e030121747120c96a02b1a),(64,0x2c11e0eca2286218e93b711b6311007684905276669011007684905202800cc096711e173d0b92288a600020f966734155c837502456f6698110b8803e012bcb24e01266419a93b27869001411007607a6410520202767a7b631100f2641052),(64,0x6d52556ec25d7a46472556f66472596c5da01a280100a01e24a69228269000e00a20a0540142807a70001a28012786b612115522c77a24f7a421601275e1751120f4e232457a473419974781fc837502456f664000811068f01407866b64804c)
]
private lemma go : (qH (gI) (wN zg) ⟨[],0,0,d_go⟩).1=true:=by decide +kernel
private def d_gm : List (Nat × Nat):=[
 (64,0x13f68bb99034691201e0005981fe2900614803a09a00464189e024182d4b180af189e01c2686b66a41420b676a03e014783221827747d708286551859e8d360236c5034182d4b180af189e01c2686b66a414a0aeb8d9aa78322182774781f81f),(64,0x18187869c01db90d6ba88d6118079fbc01160240589f690502ca0e11495400a1149ab08e795983b5d1149ab08e795905771114bbf03078299c774d65a4400411000807406e66a90502cd62662181a6d01db906e700764711da24c6ab9803864c),(64,0x69383eaa18d91168b2cb96e40790067bf099ca90b966d21d1200da85268d11ec9685a7667bf11e8857ee8d91168b2cb96e40790067bf099ca90b966d21dc24a8866b83e771c2218187869c01db90d6ba88d6118079fbc0c24a8866b83e771c22),(64,0x100310107676c30127bf05500621288000a7bf011b1b175ca90757341d9122000b7a776018665122004b7a64100c70c02492611602005806c65f0567668d91168b2cb9a43d19715ccf994ccf9941200da85268d11ec9685a766248a31129b38),(64,0xcb3116000142649121c2b7ee7bf124c9d008a7ae26a4e24b6f6020262c981c1743a346b3c8c139d3180a02379403065ec8c025000113d3167a02b002011771b632367720327bf0dd01c6c30269e602665215501e2480106646c300e649249794),(64,0x743a346b3c8c139d3180a02379403065ec8c025000113d3167a02b002011771b632367720327bf0dd01c6c30269e602665215501e2480106646c300e6492497940100310107676c30127bf05500621288000a7bf011b1b175ca90757341d911c),
 (64,0x64a64c01e1146470ed6d202a001011702b63232772268b7d01c6c20268a5244abb25464500e6c200e24267c00c0310108156c286705500620e880929df878c11ccb3116000142649121c2b7ee7bf124c9d008a7ae26a4e24b6f6020262c981c1),(64,0x6d202a001011702b63232772268b7d01c6c20268a5244abb25464500e6c200e24267c00c0310108156c286705500620e880929df878c11600488280e829120c9d226c9f25167fa4e2476f602025ec981bd743a346b3c8c135d3180a023794030),(64,0x65a185d1066ba8b03c12a0e400005a6440056d513b00092307d66b6e503c2307f200081ac70994ccf994ccf99411600488280e829120c9d226c9f25167fa4e2476f602025ec981bd743a346b3c8c135d3180a02379403064a64c01e1146470ed),(64,0xd6ba88d61210964bc013c04000007a01c64689e02468d1360be76b7728c7b496657590e49570188c911e92f00881511c777be102c6b365a189b2283e03812a0ea957014a6f14768bb99038b8c2010008f290d71b099e007b1a059251189546b3),(64,0x58972bb5bb501c116cc1dd3a0e11495412c0e400000a6f522eaa314e0c000005867aa3219ba246e502c0186a922768ebca05565e18d000097000029b660020187f31bd22c65daa0774d657aaca220f755655a8866b83e771c22203a6c015b90),(64,0x114cc16a0022771268698126bce1380ea6416467c4766012124d0e9577b823496402665220100c26c6982726ae70394922568e0109e6ad50dd00425069a6fc114cc101a000dba034265be666d1fd000c89ca7b32cbc116c1802068dca7b32cbc),
 (64,0x1320ea6416467c476601a116d0e9577b822e96401867120101476770301265994921f68e7f307973d07521472c1fdd1965b6fcc89ca7b32cbc116c1802068dca7b32cbcbbf028112a5dd0dd0168d11acc1dd36c100823000c692aa5250010664),(64,0x52010018665b3d0206c111ec187ae6ee662d6aaa62128806e40350067f1be6715058972bb5bb56ba11d7d783406f69364c70175700d67e040665116a5d018076aa468c6920386a411aa5dd0dd01b2b12200807406e66a722028268690120bce),(64,0x9800ea566d812811c01264475712b000049e2a9f1aa16ee1ffcc56912016ef221a4f0e400c0fd058972bb5bb5bb5bb5bb5bb56bac8965e1177cf065a24a8b0347b211ec18645b1dd6adb120e8806e4035691055df490b05897201c11ccf60ca),(64,0xae7b80400146912016ef221a4f0e400c0fd05897201c17a098dcd0141740000e47ad12a04809800ea566d812811c01264475712b000049e2a9f1aa16ee1ffcc56912016ef221a4f0e400c0fd05897201c17a098dcd0141740000e47ad12a048),(64,0x771210964bc0116cc1dd38d6125b38643dc5b90aa1b3296ec2418967069c01db90771c22203a6c015b90d6ba48771210964bc005897201c17a098dcd0141740000e47ad12a04809800ea566d812811c01264475712b000049e2a9f10349ee14e),(64,0x113d3167a02b002011771b632367720327bf0dd01c6c30269e602665215501e24801066479e978249b680310107676c30127bf05500621288000a7bf011b1b175ca907566d1d9ccfd127b1c2418967069c01db90771c22203a6c015b90d6ba48),
 (64,0x94c268b7d260645002244022aa925e6450fd1dd23eabb19d0108156c286705500620e880929df878c11ccb3d1ec2b7ee7bf124c9d008a7ae26a4e24b6f6020262c981c1743a346b3c8c13964101765c07b64701474f02179403c65ec8c025000),(64,0x8800069f00110029f00756ef1d98c700011dc2b02c665120c9d226c9f25166600219e8101a69c019e810d9b2476f601a6ee00778112b0726706576ba02379402c00200421ca2201474f19fab899e66266700694c67511a0ec00001e0220107ae),(64,0x8857ee8d91168b2cb96e40790069876d60b9715cb0bf8125c2b7ee9f064ce26662195670d34dc87890307db19b8c369c6b10257890348f313b65c079a6cdd07890346de64c19567066b67802578903065e21d663b66cf9c0a1e1b8c1dd002216),(64,0x110b8801a02201270224e01266413a11e69201267195011007607a641983aa825469a0dd0060081100f264105297f25c69f6c41bd00224e6721b971b6fc20f966734155ccfd127b11127ef04608c66a92a02201003466511ec9685a0246a411e),(64,0x5202401619c93b0229f092a118b8898302424a7c20b900400e11807607a6419830240189f00dd7ad1120f264105276b26469f6cb1bde18aa02179666911557831958c7bf2e342666fd1257cf97909164364c017b90a0d6c48470dd87b006004),(17,0xcb0226c9f24d6f6698112b880526a065969000e11807607a641)
]
private lemma gm : (qH (gL) (wN zg) ⟨[],0,0,d_gm⟩).1=true:=by decide +kernel
private def d_gi : List (Nat × Nat):=[
 (64,0xc586d03366f024155d622497a400212c0de0008021758c7cb0226c9f24d6ec698112de4024698112de402000a1960c00106929f0b6311886584900604a7ee69011807684905202800c6c2c001e12387c20b9e181ddb839666911557831958c7),(64,0x8c76d52556ec25d7a4647255e342766ae02224a6922646450081480fabd3262def0047d225ab7d2526456472397246c501ca690fd15522c77a24f7a421601275e1751120f4e232457a4734199976222a3724f6ec2577a464724f6ec69b12d000),(64,0xbcd1120ea95702064c15168bb996e7721201c451fd00c6a98f2782cdb774ab665b75d17b64707f67c65775c02cc77cc51120e28521b9976222a3724f6ec2577a464724f6ec69b12d0000c586d03366f024155d622497a400212c0de000802175),(64,0xa88d6118079fbc0116cc1dd3a0e1148b28351120040e495702423877a662193b9992400764712fa24c6ab9803864c15168bb996e77212012368ed00c6a98f2782cdb774d65116cc1dd3a0e1148b28351120040e4957024272651662193b99030),(64,0x83e771c221818787c0c0da88d6118079fbc0116cc1dd3a0e11495412c0e400000a6f522eaa314e0c0000058cb111a07e7397220240186a922768ea6905500817201808470c0187f31bd22c65daa0774d65c24a8866b83e771c221818787c0c0d),(64,0x11c0000d88b168d1240da8526c111ecc1dd300881511c9541340e400000a6f50107671560c0000058cb112207e73972202401878d22f68e01e7f100817a01808470c018c0a1bdb8caa08f26e4079b1b0751780080da00c21d66d0d9c24a8866b),
 (64,0x386bc64c1736d277f66ba8b040a6f13700092307d66b6e5aa22666ae14212464900b00a1280e464105901824265d00a012b5925a0140246a923368e25c64505524065d1b900814a11c00c2388a600014212400c12a0f28001fd221000774d65),(64,0xf80240108cacbdb21cbdb21cbd11ccf60f80240108cacbdb21cbdb21cbdb21cbd122000b7a7768ca122004b7a6410488236a4122008b7a66a0440107026ee13179107b6936e5a0dcb9a43d1990e116cc1dd3a0e1149546b3173794d1066b6e5),(64,0x2546721757110d90046a92497a47831997341b9b21cbd1160040e4957018222c9f249e3478a1360ea95785e78a01e65220127265119279f0141740080da010241268690114b7c66a03e01202873d6fc213966783155dffb21cbdb21cbd1187f0),(64,0x964a2b6efab374d062c3f00a80402004a09c00e94f17a09880082817f6470a165775c702c151fbcc50026bd1b966d0d917674202a7237fb00811c06008002475226a77025d6ec2657a464126f79264469b2516c50181550042548572577a4002),(64,0xd186f000c671079004cb9a4389165b6fc11dc2b02c8d612171f9d86d101f67e771a7a25167f6f7e1d00c6ee71c2476f000e65201100620e8809076d603178cc24a8869c65a03967e03011a0eca22c8720369c7a367c67e030781aee722702210),(64,0x77118893ba2b6efab313877605c02664189e02468d00811c07001005e02403e94d1820c474a65a17bcbb00c7bf0dd0046a91fb8816d619966d1b9194d6666511c7d50c20520106ca6a96be1196e8a5b8b066f702ce719608877600e671647197),
 (64,0x2846b600200c1240eca227d326c69f2626721ddc46095a690fda6f24966f01c23065d199b83966691159783155734175b4968d11a9bd0286a411eb9ca01d12a28b4968d11a9bd0286a411eb9ca01d12a28c24a4802c11a0eca22c87a48c0da48),(64,0x1360f07f925e6b6715b4968d11a9bd0286a411eb9ca01d12a2811cc9db3466224366f6caa7a24d6f6e1c24966f94b2766856d21186416f79790916470407947ee7d2c90252ce619edc2853c4700e14a11e692012272698012124072078a2201c),(64,0x734199a4f0100d6010170c3013cd9c09a6f56a41360f07f925e6b6715a4f0100d6010170c3013cd9c09a6f56a41360f07f925e6b6715a4f0100d6010170c3013cd9c09a6f56a41360f07f925e6b6715a4f0100d6010170c3013cd9c09a6f56a4),(64,0x18d0000d36c501c27a7a701224a85765a257689692e1f175d3703111a0f4e2324d7a4002e1f1996ef0958c70066ae18c07c0200326d801824a0106898362786b62707701810000d36c501cd6922c77a24f7a421601275e1751120f4e232457a4),(64,0x6f6008d2b25d7a4c0a17900a24e67217500624e67219921872c1b96a50957832218c700013da5b8f307167c6436570236c50388281f7cc520c72c1b9a08dbf6c11880aa9f3b8c0067ef13a05807c6d703276601c2520106898b92846b627c770),(64,0x8b92846b625ac481a008265400c01ea1d2586456fc25d7a4238abba6f24d6f0867cdbb3a691bb913a0bedb47fb17a00e08866889e01cbcc1380bc01adbf6d314403c00e06e02664189e024711006222aac6896c400621c80000c24e85769b253),
 (64,0x2cb4a000121b38643dc5b90034b4ab7b9f3ad32477baa7a25167fd3a18d67066b67802567e0341260ec7ff6f572b18c08e9000288232308a6000b3a691bb9b7b9f3ad32477baa7a251666e1c24d6f064c25de3427e646701127b540956e57ee),(64,0x79691099ca90b966d21dccfd127b100411002406006479505202c0106c469012a06ec4105a6ba19879f23c7f212402403a08a795052cf5110bbf0308470dd22a65d65111b01a03679400e873b9804422898a00020f68ec6611678801c022010),(64,0x85a7667bf11e8857ee76711cbce13206607c7a601001c69012c06e0746ac04c7b819a79f01c6522210101180200c665f0567ae11cbbf030b8c99c8f290d691099ca90b966d21d1200da85268d11ec9685a7667bf11e8857ee8d91168b2cb96e4),(64,0x95a05925118bce12e06607c7a601001c69012806ec4105a6ba19679f018a2c0101140200c6dad04c02472b1140240589f600404c03400e83b00081ac70d127b1ccfd127b1ccfd127b101c77d739be1030112008056014076be102c68d11ec96),(64,0x6bd1fd16ec300b917609c800170c300066bd0046bdd169f3008b1dd6a262c98251689aa500c12092a74d06a00e6419acaa19a410eb880527667d202083b0188431800d6aa90166520b96d521b73e689014e1815500a6520110068a0210bf165b),(52,0x17b64707f67c65775c02cc77cc51120e28521b9b49170c307590e49576ca6bd11e92f00881511c777be102c6b365a189b9903412a0ea957014a6f14768bb99038b8c2010008f290d006987002)
]
private lemma gi : (qH (gK) (wN zg) ⟨[],0,0,d_gi⟩).1=true:=by decide +kernel
private def d_gd : List (Nat × Nat):=[
 (64,0x75dc89ca7b32c6766d75dc89ca7b32c6766d75d177e1e727c5d8281f788166d1750066c3188d4b6c38f00dda3f17be2a9f10306d30fd7fb1460aeb8d9aa116cb31fd0066c3188d4b6c38f00dda3f17be2a9f10306d30fd68d1460aeb8d9aadff),(64,0xa716d716c0200ca0101756ef05166daa0177e1e727c5dc77881734175000177e1e727c5d8281f788166d175000a45d1eca0b32c6790b85b0d8e16191a97116cc26441908586ef19964d177e1e727c5d8281f788166d175000c89ca7b32c6766d),(64,0x23b82a00a67101105919d6a50519bc12c00a77605c026afc02468d0067bf6c1b1167f0097cf16fbeb647029b666672766516f71456a30000996470236c5028a547cf1290000f3dd5b6600276b26e69f78a079b5775d23982ad370110086a91ff),(64,0x6ef05166d1b9194d6666511c7d50c2052010c8f11c9cc6d38a76ec20785921bd5565a1910000bf8db6dc74f1fb6a3dc46471910000bf8db6dc64c25d67f6be757177743a4202427895019400a08a03eaa500822c03e6bb27069f7d2079c4675d),(64,0x6551456a30000bfdc4d382056a3dc464c1456a30000bfdc464c26367f6be701111d107d86696470256c9da602c27e950140c0b08a00003c02000600823203e6bb27669f86007927c00475d24182ae19011059d370dd0086a91ffa716d7652199),(64,0x1002cbcc19207a01a8536d364ce2600964c177743a4202427065169b1916b308ba4275800d64c223a4264526869f74107994a75d23382a6e40116a50519bc13877605c02664189e02468d0067bf6c100812007001005e02403e94d1860d6649),
 (64,0x64900d65e111d107d86696470256c9da602c2706516f713f6a36b308b6950010027eb02883764c13f6a36b308b6950010027eb02c00c26469f74107994a075e1899cb3a6910116ef05166d1b913010e6a066500211600001ec5301007001202c),(64,0x6b686700418edc201e0120187e70fd26516e0d866665b977c89ca7b1dc0c6eeb3a907c6790b116c18020d1eca0b1dc0c6eeb3a907c6790b12c00a77605c026afc02468d0067bf6c18a767f6be11b64e65c01181866c64702778903000c1860d6),(64,0x6d31fd6c10b910ea5d018076d0126573866600825069a00625069a01025c7ef25c00866825de1419b8d202c69011c98d05299019b8d2c0d19b8d277119a93bad91e100c6711dd64d17b0000eb6ac051006703012116b750946410527ae703272),(64,0x93b6e41e10066bd1dd64d16d0000eb6ac84f1237d76d27d8b980346a511ca5dd0dd01b8b12fb38b98b5d260698122bce1340ea6416467c402469012ed0e9577b82309640186c220100c11eb7c72576626e6ae6c394922168ead509d00c7bf099),(64,0x64365e69b029b66dd76dea6f195670657833029b66d0265e1990000c1b66cf90028361e10126591dd00625088a67101187d1750029f00756ef1d98c71720a080016cb7e00cc3a0d8e1618d8d202c69010e98d05299018d8d2c0d18d8d277118c),(64,0xea6416467c4024690128d0e76c04c75822a964014671201010114b7c7257666c3b8c9498f287d09d6a51fd806a28cb0bf8125c2b7ee9f0128c9d00825e6fd25967fd3a195670657833029b6695367919807064100604c7b869b65a13b65c079),
 (64,0x64c26967f6be8729f5a42024024659012d2d00dcdf21fa42ce6274679a1107902265975d24782a01a65901127277018391e2707a700478d2038592039aec74214bf1de38c7b49828125b38b9803092511400807406ebe102c26469011cbce12e),(64,0x7151187f00ca0520100186651189cc7b27e46ec203859217966e0967f0097cf9f5a4202401a6ee0137db1f584b028a547cf21fa4264527269f88b07901865975d23d82a01065901100c81b179cbb2666b619dde3715a08dbf7b2006e1f004e1f),(64,0x6c100685f196b2085f25e645099c4771d17f7cf07184b02c2767a701281b17fcbb26c6b60046ee24d7a422865d1996ef1b9715a33e3924da7321373ee3472118cb2072125464509994a71d1757cf07184b02c26c7a700881b175cbb6a50dd19d),(64,0xc4771d17f7cf07184b02c2767a701281b17fcbb26c6b60046ee24d7a422865d1996ef1b9715a33e3924da7321373ee3472118cb2072125464509994a71d1757cf07184b02c26c7a700881b175cbb6a50dd19d715a33130c6500e06e026afc024),(64,0x248286551356b304dc6a6a26579f103417e841c871410000e3a6c01b6c5d6b1416a300009569c0236c503464c1410000f19daa106dd6c309d7e7da46a92497a478319966d1b9a33130c6500e06e026afc0246c100685f196b2085f25e645099),(64,0x82ad37b5624a85724d7a4002e1f175de38c7a08dbf7b200672118cb2072101665909926e77017f91e26c7a700424a85724d7a4002e1f175de38c70066c3184b206c38f0099a3f17791e6d30b9b342457a420c01275e17512cc6500e06e026afc),
 (64,0x1751120f4e232457a4734199a08dbf7b2b1166671d69b21dcac02865e69b21dcacbcb78ab5864c6f717f0000d387e00627e69f00d648c496d522976565702301097b77100e26e66478a09d7cf17f0000d36c594b78a0bd2787a7e19099000239),(64,0x88b05900a70307965e1390000f99daa106dd70309d8470997110b91160f284204c6602497a46d61bd7341b96d52556ec25d7a4647255e347d288c1720969e56ca7d2c9025264564719d00008386d01bc5da690fd15522c77a24f7a421601275e),(64,0xa6d03d78902c00c172d0d65f05402064c14768ba6d03d78903000e6522011760d8666929df866d1fd112a6284204c01c7fb00e18c93bacb69b19100007b6e570279e69b1390000eba6c01b6c503083522a04069ad3e2657ba27864624982a002),(64,0xbbf028112a5dd0dd017fb1480c065f01a03801c226c9f25167fd3a1856f169c043b6695300c172d0d65f054020a6f14368b6f169c043b66d0200e6522011760d8666929df8dff112a5dd0dd0168d1480c065f01a03801c226c9f25167f662189),(64,0x7b819a79f01865920100c118b7c7257662686ae6719498f290d0029f0099e0016ab7e00c0b91720a080016cb7e00cc3a0d8e1619581866b83e03069010e98d0529901858787c0c0d195818d6118479f6e41e10066bd1dd64d16d0000eb6ac051),(64,0xb3a00611898d80e02869011298d0529901898787c0c0d199818d6118879f7f31e100a6521dd64d1710000eb6ac05166d21d00011d7d76d27d8b9803416cb7e00c116a5dd0dd01d62129b3869383e7c281511cbce12e06a8ef91b690128d0e957),
 (64,0xa5dd0dd010086a912db3869383e7c2767120bce13206a8ef91b69012cd0e9577b819e79f01867120100c11cb7c72576626c6ae6c494921f68e7f309d00a7bf099b1b1fdca90b966d21d16e00009e03872368d1760a004c7ad7bf8a767f21b755),(64,0x6c3b8c9498f287d09d002e1f1fd994a0592511400807406ebe102c26469011cbce12e06a8ef91b690128d0e76c04c75819a79f014671201010114b7c7257666c3b8c9498f287d09d6a51fd994bbf0281200da852d1e7d76d27d8b98aa17bf11a),(64,0x6a07c65f0440100281260e400005a68900211402004807c65f04401002c22c7f211802005806cdad04c0246d60bd7b1a0592511400807406ebe17eee1f00411cbce12e06a8ef91b690128d0e76c04c75819a79f014671201010114b7c725766),(64,0x17b6f184b75800d65e21ba4264526469f6cb07900e65275db3ab1b01119d65b0511187f00f80240108ca1189cc7b27e46ec203859217966712112016048080bcb036aa881b179cbb87d0dd19dde390e8fd00411802005806cdad04c028888114),(64,0x8f290d71b099e007b11149cc665e391ff8592139668a767fc8616f743a420240106a96f717b6f184b75800d65e21ba4264526469f6cb07900e65275db3ab1b01119d65b0511149cc665e391ff8592139668a767fc8616f743a420240106a96f7),(64,0x73ee3472118cb207212546450998f0737b8003685e00aaf90b900881b175cbb71b0dd19d90eb496657590e49570188c911e92f00881511c777be102c00612e06a8ef91b690128d0e9577b819a79f01865920100c118b7cbe17022686ae671949),
 (64,0xd6bbc90a39de64c12f6a39eadc4c7080619db21e3924da7321396669f112016048080bcb036da781b175cbb71b0dd19d90ebf2e06e02e17df7841c8712f6a36b2023d380236c5d6bbc90a39de64c12f6a39eadc4c7080619db21e3924da73213),(61,0xa9a25c77024f6ec2577a464724f6f600a010b8089f01cb1d69b17b0000d387e0047d200827069f7d20bd01a83b1828410106472536c57e2987155d622497a421001275e17590ebf2e06e02e17df7841c8712f6a36b2023d380236c5)
]
private lemma gd : (qH (gN) (wN zg) ⟨[],0,0,d_gd⟩).1=true:=by decide +kernel
private def d_gl : List (Nat × Nat):=[
 (64,0x6a51fd89190ebf2e06e02e17df7841c87c267c9bc90a39de64cbc90cd8db6dcc7080619dbf2e06e02e17df7841c87c267c9bc90a39de64cbc90cd8db6dcc7080619dbf2e06e02e17df7841c87c267c9bc90a39de64cbc90cd8db6dcc7080619d),(64,0x1860a864103e85e6cbc840bd71164c1336a36b369b7200236930027eb03873d6fc22b82a8bd7b100017b64707f67c65775c02cc77cc51120e28521b9b2100812a048098014036c8f78119008cdc1264651977175e2a9f177178d203cc522c8a6),(64,0xd1eca06a9ca3cbcd93e16191a97116cc26441908586ef19964d177e1e727c5d8281f788166d175170d5d6657e488a6cb1860a864103e85e6cbc840bd71164c1336a36b369b7200236930027eb03873d6fc22b82a8bd7b1170d5d6657e488a6cb),(64,0x70218893ba2b6ef1dd64d6621916f1647035c5db8b2018816d31750002219c102367966024976dc66d93e16191a97116cc26441908586ef19964d177e1e727c5d8281f788166d175000c89ca76a9ca380566d75dc89ca76a9ca380566d75da45),(64,0xa28d93e16a487eec22a48c0da4877118893bbc0d9367f65a25367f25b76d64725388a72101c110b887227ae721e308f064719700008386d01f64401c8470fd011ce0ca322887f031059d93e16a4802c11a0eca22c87a4802c781110076849722),(64,0x77025767f25fd28269d4f24dd8a24ca319f49f00316ef1d98c7d9367f65a25367f25b76d64725388a72101c110b887227ae721e308f064719700008386d01f64401c8470fd011ce0ca322887f031059b4968d11a9bd0286a411eb9c6eecc3806),
 (64,0x9f00756ef1d98c711ccb325c77025367f25bd28265d4f249d8a248a318977bf03166d1d9cb026077025767f25fd28269d4f24dd8a24ca319f49f00316ef1d98c7cb026077025767f25fd28269d4f24dd8a24ca319f49f00316ef1d98c7cb0260),(64,0x643a77cc3680075715b49828125b38b987716a9129b38b987716eecc3806a28cb0bf8125c2b7ee24ca3165519b8d202c64c69b1938187c00306b314165c079a6c03567e0347c919b8d277119a93bad91e10106591dd004e0876d0069f0055002),(64,0xbd26cd9e1350000f174f0236796bacc36800757159ff8d6177743a867b26b3121c6a818a7102496569b121c6a818a717668ad757183cbb27665166269b2096a387e00ed2d1b485800c78a19900893726773c262d08b571b9b9d0bd26cd9e227),(64,0xd08b9d0bd26c6b6711aa01310000f174f0236796baae978c13010e6a08d613190974374f0237307b26b3121c6a818a7102496569b121c6a818a7176670300614a060082641cf802427692a136c0b062c3e03cda793726773c262d08b571b9b9d),(64,0x64c2116a387e27e6b619d0166a925f76d8ac0558470fd7110b9000c2e65b75d12d90974374f023730ad31336b304d818a2f9f10308d864a64c18d818a717661900c474a00d64c18d818a71766703016132c0b062c3e03c76693726376d00a256),(64,0x2586450fd0118f000025b76d23687f0317110b9000c2e78ccb0226a3725767f25fd28269d4f24dd8a24ca319f49f00317831958c7000c2a8ba6f38d865e12379a0458b066f0288f00141928101ac8580121928106be69b6551ff84ba568ad003),
 (64,0x7d21b9008264a3126d76d00626469a03119d23c65d19500e6ee25b76d847cdb227643a77cc36800758c7000c2a8ba6f326a77026167f26976d64726188a27e64669b7571236470ed9096687ae8b92846b625a6456471a500008386d01f64401c),(64,0x90502864c13f68bb990346912016ef1fd059976b34177743a867b201e12c9a880223e65d0061a00c00106891a885800e196d5c69b1318788e665701364702767e0380122766466621b300007b6e5028b632240560100161a093b002bcf1bd010),(64,0x2367f20081149ab08e795905771114bbf03078299cae978cd937ba11000807406e66a90502cd62662181b9992400764711da24c6ab9803864c13f68bb99034691201e00059d937ba11000807406e66a90502cbf8662181b99b5d11007e06e66a),(64,0x8787c0c0da88d6118079fbc0122000b7a7768ca122004b7a6410488236a4122008b7a66a04401070265912200cb7a64166a722771e0873c9e980789190e1160240589f690502ca0e114bce12a06607c7a601001c69012406ec4105a6ba19279f),(64,0x440107026ee13179107b6936e5a0de0873c9e980789190e8fd00a10e024058ab202ca476eecc39941200da85268d11ec9685a766248a31129b3869383eaa18d91168b2e0873c6710790067bf099ca90b966d21dd93e16a8866b83e771c22181),(64,0xa05a476eecc399411ccb3222a3725367f25bd28265d4f249d8a248a318977bf0317341d9a05a476eecc399411ccb325c77025367f25bd28265d4f249d8a248a318977bf03166d1d9122000b7a7768ca122004b7a6410488236a4122008b7a66a),
 (64,0x11579a0f972466f70270301200a12a0e20140366ca9376be25766600e6c209db9d0bd84799c227643a77cc368007590ea059251189546b3189d10d3603d78903012a0e400005a64475013f00092307dd3603d7890342307f20009f465909d994),(42,0xc2aad3bb123077a833bb100e79e1a885800c6c319996525b73c256d0822e65daa0c2e78ca9a828177743a867b26b366211579a0f972466f02896569b662)
]
private lemma gl : (qH (gM) (wN zg) ⟨[],0,0,d_gl⟩).1=true:=by decide +kernel
private def d_gh : List (Nat × Nat):=[
 (64,0x73c256d0811e00014600caa0c2e78c1187f00f8024010018828177743a867b26b366211579a0f972466f02896569b66211579a0f972466f70270301200a12a0e20140366ca9376be25766600e6c209db9d0bd84799c227643a77cc368007590e),(64,0x833bb100e79e1a885800c6c319996525b73c256d0822e65daa0c2e65b75dc2aad3bb1230a3726167f269d28273d4f257d8a256a3125b73c25669a03122e65daa0c2e65b75dc2aad3bb1120000146649833bb100e79e1a885800c6c319996525b),(64,0x65daa0c2e65b75dc2aad3bb1120000146649833bb100e79e1a885800c6c319996525b73c256d0811e00014600caa0c2e65b75dc2aad3bb123077a833bb100e79e1a885800c6c319996525b73c256d0822e65daa0c2e65b75dc2aad3bb123077a),(64,0xb496657590e49570188c911e92f00881511c777be102c6b318da6d03d78902c12a0ea95701464c14b68ba6d03d789030b8c20100025573c9e971b099e007b1000c2aad3bb1230a3726167f269d28273d4f257d8a256a3125b73c25669a03122e),(64,0x6ee25976d00a9e622c8a66a51fd80690ed9113674d06a76603a6457c825776de3cc42d99b21647b1fb31c11781198084dc1264656198082afc6d878d6626f71f7a2f9f1cf5ac725f7a400c6c41bd00c6ee25976d00a9e622c8a66a51fd80690e),(64,0xa2f9f1cf59372697a400c7211bd01a6a926376d0188a52368a62328ed7116fcd99d9113674d06a76603a6457c825776de3cc42d99b21647b1fb31c11781198084dc1264656198082afc6d878d6626f71f7a2f9f1cf5ac725f7a400c6c41bd00c),
 (64,0x8a52368a62328ed7116fcd99d916f326a69000ebe8dc123465d7ef196082afc6d8d3e69b205a2f9f1cf59372697a400c7211bd01a6a926376d0188a52368a62328ed7116fcd99d916f326a69000ebe8dc123465d7ef196082afc6d8d3e69b205),(64,0xdc123465d7ef196082afc6d8d3e69b205a2f9f1cf59372697a400c7211bd01a6a926376d0188a52368a62328ed7116fcd99d916f326a69000ebe8dc123465d7ef196082afc6d8d3e69b205a2f9f1cf59372697a400c7211bd01a6a926376d018),(64,0x819018bab75d177e1e727c5dc77881734175000177e1e727c5d8281f788166d175d916f326a69000ebe8dc123465d7ef196082afc6d88ad6f718b8787c002c12cd3b00404c97f18a79fad91e12368a62328ed7116fcd99d916f326a69000ebe8),(64,0x7e466600a12e00a0bc0287126c6aa8815228654028014266d9eca38bd715cb06c10062666ae00222e03c6bbd3e2617bad2d26776d00a7030110067030310046c400c9f005500424ca3121770e819da09f00756ef1d98c700011dc2b02ca6370e),(64,0x9cc1120001100226cf006b37b1dc0c6ee25176db1b0116d603165b051a08dbf22a87f006ba46ee662d6ae0876d87d011691031de38c713010e6a06657e466600a12e00a0bc0287126c6aa8815228654028014266d9eca38bd71513010e6a0665),(64,0x662d6ae0876d87d011691031de38c773888a26669f7507571170026f7979091765da10156d101f6bca1264caa26c426c6b687b004188dc20066c601c71b6fc24976d65b011a08dbf22a87f006ba46ee662d6ae0876d87d011691031de38c7114),
 (64,0x189941149cc1120001100226cf006b37b1dc0c6ee25176db1b0116d603165b05112cc6500e06e026afc0248286551356b304dc6a6a26579f1034d16c026471416a3743822a100247e7da46a92497a478319966d1b9a08dbf22a87f006ba46ee),(64,0x80ae6f979402073d241000ca38bddff00017b64707f67c65775c02cc77cc51120e28521b9bf2e06e02e17df70aac02647bc90b9822a1002080619dbf2e06e02e17df70aac02647bc90b9822a1002080619db4966511a8857ee6a921370e819),(64,0x6fc9f4659bb90066c31880a26ac6d40046c38f00dda3f17be2a9f10306d30fd68d1460aeb8d9aadff00017b64707f67c65775c02cc77cc51120e28521b91160040e476c04c01c222c9f24d88a6cb12c0ea76c04c6ca6cbc84201268690648174),(64,0x3c26e86600025573c671015929df89e10066c31880a26ac6d40046c38f00dda3f17be2a9f10306d30fd7fb1460aeb8d9aa116cb31fdb7b0009a5ad32477baa7a25188a74118e0a26ac6d4004741252b7d26c69013674d06a02a6498e202c8d8),(36,0xb7b0009a56651200ec000054010d6269b247666008a7a25588a8361380e46ac6f500483623e7f2c4581399f11e064a7001e0066c0668)
]
private lemma gh : (qH (gJ) (wN zg) ⟨[],0,0,d_gh⟩).1=true:=by decide +kernel
private def d_s4_ok4 : List (Nat × Nat):=[
 (64,0xc9b8e1024a4ddf979f7b2df2cdd6d4df4827a4ddf979f7b2df2cdd6d4df4827a4ddf979f7b2df2cdd6d4df4827a4ddf979f7b2df2cdd6d4df4827a4ddf979f7b2df2cdd6d4df4827a4ddf979f7b2df2cdd6d4df4827b4eb4eb4eb4eb4eb4eb4e),(44,0xbe7f010c06668301c7fbdf979f6c1df215294f6ef0fd8c70c2cf610c06668301c7fbdf979f6c1df215294f6ef0fd8c7642052c9b8e1024642052c9b8e1024642052)
]
private lemma s4_ok4 : (qH (vG) (ug zg) ⟨[],0,0,d_s4_ok4⟩).1=true:=by decide +kernel
private def d_bo : List (Nat × Nat):=[
 (64,0x1f280802ec8800686001e02e036b751180866d886028270022879d14075622674427069025669a26e8661216a40281b607e00c25e6adca500ca907d16af010022c8800a074a726ae022dbd01400826069f02e0f613e0102687002646ad82ec3d),(64,0x69a12122c7f21f8bf31f46843fd82707817a8da1f20686fd24d67f217755ca2032c88006ce901e032036b751180866d8ce928670022c79d14475622a74427469025a69a27286612100881b029a5b95b6638098ae0306a54a9059ca507817a8da),(64,0x321e6b6a27470001483b010a2c00c8a900ab46846c3da4d06c1706da07c0141f680866223f6cc6ca6ee6be0c764769b13b6db72b9c100a03000c65200c032c88006084a72712032dbd01400a0dedb966e03023601027470000424ec7d002254),(64,0x3221ea136a004000026d00c1b902c22085211612007c00c32103e8ad1cc8f503c7032010309372688f902e7210bd03c02221601e6442007f60168b95cd02479e1028960226c348928469067903210812c0182829b3022c8101a0cea587d1002),(64,0x6480046f703d00665a03b00015fb0f6de00301181200200303800e2da7ef0a421275f2e80040550042da6980a48397369a307907e9872d200403a05c2186e12d00045850122b40080120346680321100be0646582b40082fd05070300c030668),(64,0x320ae05812c018270700010a2cd519fdc3d00cd21e2cdfce13dccc8800e074bf46be033a5b00072011565e02d9e0a967c3ad219079f00c6c202602221675f02401a21e75f02e2866fd03b9e0dd590995ba2164ec8e02c06a72100865575700d),
 (64,0x1c7822c8eda76c200618aaf189e8dc6f30121ec79901a0cea587369e21e6b6a274700014a2c01083b00c8a900ab468461140000dc8b1121db8a908626afdccc8800e074a7200803203600405a11400806295002800c6f3664022dbddb3264889),(64,0x8890100861c46dc7ae00c03e10011477c6dd6c900e26e01400200c03e10011477c01c5cd00a88b34500e7210bd00678a201278700018a2c01483bad548900c8a900ab468461140000dc8b112100cd21e2cdfce13dccc8800e074bf400579a720),(64,0xc8800e074bf401f6e86d50edc0601f648789aa22686856d2b541cb822c8eaa87bd6be8330910000e179a08d902822002a0c00eafe6f30121f079900c09204c10ecdc67b69f00a0320f00de01404e6452746ae1a08f501072101e1f079900c88b),(64,0x21d8e02578903412100cd21e2cdfce13dccc8800e074bf400579a7201c7822c8eda76c200618aaf189e8dc6f30121ec79901a0cea587369e21e6b6a274700014a2c01083b00c8a900ab4684664c021d8e02578903412100cd21e2cdfce13dcc),(64,0x69f00a0320f00de01404e6452746ae1a08f501072101e1f079900c88b8890101f07f57af08600acdd93f0200026c900e26e01493200a1520646dc01c5cd00a88b34500e7210bd00678a201278700018a2c01483bad548900c8a900ab4684664c),(64,0x7e5ba86f78d57115edce0ca223f7f71d885600cd21e2cdfce13dccc8800e074bf401f6e86d50edc0601f648789aa2268685cde091000191822c8eaa87bd6be8330910000e179a08d902822002a0c00eafe6f30121f079900c09204c10ecdc67b),
 (64,0xb37946d2d5a27c6510157cf80327a95e71d06d95b65765505b72b0056870342087e5ba86f78037115edce0ca223f7f71d885601eb43c0771c6f7c3c6b300f7cf0bb6d50fb7946d29bee0e03427c6510157cf8d527a95e90266cdf5de592e208),(64,0xa0d09f273d00a12e75600e6bd6c90221ee00004c01821a9366d338580ccdc160a8a01eb43c0771c6f7c3c75a6f70bbbb60c56f9d5a90266cdf5de592e916ba86f78d57115edce0ca223f7f71d885601eb43c0771c6f7c3c6b300f7cf0bbbb6),(64,0x6470356696486c9001a6a03800629a64601d65e029ab8bb60c56f9d5a004da82a06ad22e8081049f222c77328e72bbcf28c89236502481b02900080327e79c2546450002297552557f700c6ee14289521867d2dd19d05920c67d2fd1d8856c34),(64,0xba86f78d57115edce0ca223f7f71d885601eb431da686066c6d0f684206269702820ed5925167f8f2176d451989c01989c01989c071c0838a300010b70b01dd418136406870486bc71d083b1c04b70b0177248228136406870549026b399c125),(64,0x6486c9001a6a03c00628464601d65e6f70bbbb60c56f9d5a00494c28a6ad2188080ee9f221677327872b836276892365ba86f78037115edce0ca223f7f71d885601eb43c0771c6f7c3c75a6f70bb6d510d6f99bee0e03490266cdf5de592e916),(64,0x79a111b748e428070001c81b07b87120c7e51ec70d2396cd24d7ec22a77a1ff85922b032c741dc85666d4c901eb43c0771c06d8a300010b70b01dd418136406870486bc71d06db1c04b70b01772482281364068705471d0c76b3123657035669),
 (64,0x89ca6a002054296645812649023c49b61b6100200b02204000200f0aa00200300104d00207dda10350010150066de64ada3058294def04e65902c094a3c2ac79c22100a1c80ca00c27eb7d29869027e69a296866121004a11102b9771d07b8a2),(64,0x70d2396cd24d7ec22a77a1ff85922b032c741dc85666d4c90221be014bd468d022b43c0871c07b8a2000127b746f470202c01c23e68927268a00c1c00d2664da801627e69a00817812464900b64a69901c98179a72069b0ab6bc04cd1064704d),(64,0x4d00207dda10350010150066de64ada305829adef054659032094a3c2b279c01610a18600c2aa7002210101c00ca00c27cb7d296b6227669a2948663a91216bc64a9db68b79110579a00f6470376696f403c0fab9701c81b07b7b720c7e51ec),(64,0x68d022b431de686dce01c23e68926adb2a110121b80d26642989a927669a00817612466416611e89300b65e007b6e66c79a72069b0ab6bc04c64e06464704d89ca6a00205429c645812679655027b61b6100200b02204000200f0aa002003001),(64,0x77185f22e77822679d13e75622474426e69025469a821241121b7764c25d88a00c01c1ba6bb0600187ae00c01c0c80f00106d76f5dbc6c32167e52789a001cb3f27695e182bac8f00111fcc8a0697b71faa66c072276cd23b7ec0221be014bd4),(64,0x86612171d06dc3b220778ba806d871d51d96ca5a440021909c01909c01909c07502497dc1eb91113a89500c02691200624a68c71202622601601400a24edb213a756c466c902e1eeb6a27486620870f1ec6e6006d2e01f8e695b657872047a7d),
 (64,0x8e475a00b008060b1c065e20007b0400e03cdebc3bcb7cd3bc480cd9707817a8da1f280871c06dc76d438e46bc75a06db1c065e20a8988c03c86d69b06dab86d50b97946d2d42a9403428cac500809804a17e648a5928aa6528269026869a280),(64,0x9058a8a607b7916bc480cd9707817a8dad480062766466620196edab86d50b97946d2d42a9403428665101f6ed7b7284a650047d222a77822279d00365e069bb2105a2f0376696f4034220744ba806d7b7d51d96ca5c34a3ab8b71c077c76d43),(28,0xc34a3ab8b71c077c76d438e475a00b008060b1c065e20007b0400e03c71d0d1aba6576550436bc72bdb0)
]
private lemma bo : (qH (List.range' 0 293) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bo⟩).1=true:=by decide +kernel
private def d_bv : List (Nat × Nat):=[
 (64,0x1c23e68927298c66200b98179a72069b0bb68bd10d036e889c6c964600204c038659016094a3c29679c121004a11102b9771d07b8a279a111b748e428070001c81b07b87120c7e51ec70d2396cd24d7ec22a77a1ff881228d201dc85666d4c9),(64,0x1c364ec8e9340042806466be65575d69b1698a36c900900e024002ce94892167e565e65a21d73edc49600556d117b95973e87eb9d0bd8470b922a77a1ff881228d206ef4c98270221be014bd468d022b43c0871c07b8a2000127b746f470202c),(64,0x6085f2dc00475d0a622a00c04426e6965a92ccb6203a042220dc02ca95e03204ec5964403a1ee074dc02c079c01829e64617e7562b67000526a917012669201c27a95c008da802e836012b5e0dd118b9700c1ba9eb00427668a3a9e1cbc5720),(64,0x75869b65a2056780356c599002b64769b1bf68bb6d9026790300226ee0116b3bc57201c766cc8eaa8b5e01003202023e8622947122ce6460156d505700023f64796c0122d469470103b6b365a02d8f30450001c364ec8ebd32d40085852de004),(64,0xc0fd6de64c00b75a06d733724bde6780498a2dd5b92a896f40541216ac12e062af1b6b024262b7d02084312e12cd542407f20d2b4f220b12200c8a06d7b71fea66d96827e290261be014bd46c165e06dcb401d6dbb510448f0e1517f8b06c5),(64,0xba60000a5657872047b9f03c12101484312212cd542347f20c6b4f214b1290f827e2964c25969e6d700c12e0628b7b6b7b801b64c00b75a662061733724bde6780d9669844822a9405001027498c03c1f8aff23470f00628c6ae286698648286),
 (64,0x7ef04071d06dc3b220778ba806d871d51d96ca5e29e391ff8811180e0a7101c7387dc1eb911132d527e469e7d303891200625c68c71203822601601400a26098c00365e0117b90457d8dee000059647978047a9604021a70f1fe6e682265e061),(64,0xf76d2b736f40300146f336500807e1e464965a07195b786760c806d346182ecdc160a8ac34a3ab8bd95015060b1c065e20007b0400e038debc3bcb7cd3bc480cd9707817a8da1f280871c06dc76d438e464864603103ab1c065e20003002697),(64,0xc86065bb2105a2f0376696f403400a07ebf47570697b726e6ad20270f6470658ce65c03b647025962678a89d3200e04c121c072276cd23b7ec00ca907d16af07216209400c73dada9ef6cf23672e71c07195b6d2d436f40300166f371d0716b2),(64,0xda526e7d3224773004ce91b40b06a00fd6ac128062af1b6b02425cb7d01a84312812cd5423a7f20ccb4f21ab121e270d22f6cd2437ecadd827c34a3a73d65e0738ce65c03d6a2962678a896f4044a607b7916bc480cd9700c07e9047d124c98c),(64,0xc20ac64106895002c01a6ee14075627870001484312212cd542347f20c6b4f214b122e1add827a4d0d6b2f20ed5925369e6d700c1280628b7b6b7ae02adfb6447a364c00b64c071b5472069b0f78448226f404403a65901a146756298700226),(64,0x75d1dc8580446c2b7629e6c00462206e129c95e03884e7fe0837b72149b402002823e6491f27f628879c01e7a00837b70228a900c79e241688862ac35692e1ac42168c680ca09a4d0d6b2f20ed592497dc1eb88e0c2cfd7e469e6d7010064004),
 (64,0x7dc1f588e0cccfd64c25572e2418bc64701978bc851038a389c6de00e02800c01c0400581c401a6ca01001a1da07601e01800a01c0400581c401a6606551dda9700a01c02611cc916ea0300282b469000877c006dbc0eec9103201e0342b2004),(64,0x75f0487f100cb5e00c0aac030306c35a901227e69fb5e5cd28e95e02a84e00b65e75d071be09da64e678a896aa0402069b401202823e6491e47f627a79c0107a075d171a216696aa8768a95697cfcd62168c680ca09c34a7800a6bda3b8d895d),(64,0x121dc00405e6dc01c2906c027e6aec4d2b0c5f24ecf688d7cf1e1a9700600c164c9105201c06865204424c8f900a00c164cc27e22b469f2c20080bd28ac7200c1e08580546c21990082a86aec4d0792ae00407564ca3225164796c03403a212),(64,0x65400221e04277c01c69004210811477c76b65100221e717020028268c9228285e0100f01860104a928c79c28870002883b012703221022b4601c6a74652e1c4531d21e8c6e389fda09c34a7800a6bd01023a01e6646b98a772ee322398bc01a),(64,0xe6a70146bd0126bd0186afbcab117dc1fd88e0d496794b0760760fc65fd4c028690070df365f08202465400a02ad9d0bc0c006264001602c02265266800a02ad9d17e06269501202c020ad214612669200886068a02a1c006200067b0246c2),(64,0x14953ac6028ac6028ac6655195a9700a11a0620906b003601c82169011ac9105201c8ac00400c11a08687305276800600411a0f47d503465800411acc26ca2746ae7410bd012659c000798f00b98d875d19485822865db76569c376af0149cd),
 (64,0x65e02d6696f40300240e418a64969f018206717020294700030074bf466208795ba216696aa02002e8a901870322102683b004d2d2458d078a565b57585c4531d21e8c6a3a5ed00ab4684602672c15400004a8637bc64c23f72e22b6887d1e28),(64,0x85800a6f3b765692128c6a0900cd21e2cdfce1308600815400093f94d01ac596cf6bd0126bd0186afbca04477614a64104a0166dc028276690da000a01600a77604610200006a01803401e6c20061a0af189e01c0267c86559770877cf15d6d2),(64,0x6bd73872ead62318d0032ac6032ac6032ac665519fa9700a1240620906b003601cc46690124c9105201c01e81500c1240868730527680060040e87a505807c6410179e2030689124cc26ca27e6ae88b0bd0126c300678a079240c72b5775d19e),(64,0xa940580146c32210080861e464965a07995b7867602746ad56982146121a8c69fdcdc160a8acc6acb71c039ba98cb99905475a0136a2b8a0a1b92b9b054902663996840047b9299905802483b01281c07b871a39d682398d0ac3ac4d83b2b006),(64,0x881c07195b786760c80a8fdb8a908626af010d3f6bd07a16209400c94a64c25572e2418bc01c23672e01165e079818be06d274f00f678a896f40480247bd15075628870001e6f39026b20716d10456b365584f04b6d10116476e20177c9011),(64,0x5696d30752128c6c3d8ccada251664649ad6d04ba904bc23058d00b8a09d9bab9b058d05996840043c2305c01a83b00881c07195b786760c80d838ccada9ef6cf23672ed04ba904bc23058d00b8a09d9bab9b058d05996840043c2305c01a83b),
 (64,0x75003382b03c73dada9ef6cfe2801481773e79169b10787c035669d3200e03c9656551ada9769013208687305276892a11a0f47d5dca00e01611acc26ca94c01c7030bd00c78a01c6c2c421ac8580186f319900c2646980368396cf7f1234c72),(64,0x8a270b7fea30e11b0c9656551ada9769013208687305276892a0de7a505807c6410179e203000e01611acc26ca94c01c7030bd00c78a01c6c2c421ac8580186f319900c2646980368396cf7f1234c725696d30752128c6c3db2b006c150cdb42),(64,0xa30716b0b8280330000936709416b1a30716b0b0046a922b8bc6d656566d585cc68d865e0778ce65c03d6a2962678a896f404401281c039b4ca39d682398d0ac3ac4a8fb2b006c150cdb4275003382b03c73dada9ef6cfe28014817000093e3a),(64,0x441be6b2e8ccada9ef6cf23672ed04a2064e79684f0637d08d16bce1200a058d00a206780610000b57d0a956bc72bdb0054d05a2064e79684005b7d08d16bce1200a05c01a83b00881c02f83104b6bc80983f040c80a8f6db0000936709416b1),(64,0x64604801411817600c02a26268a3210182846462067f601694c5cd012280646108896010ce948928a65100f65e0cf7cf11bbb402c2889b300825ab1500425ec7d00209000a14002800899501681b0cfc3827070000478d249cfa1fc6844216a5),(55,0x9cb20a79d081909ad18c26f99c103382b03c6c1080c6500e0f2c3e0506c00286d300c09017600871794b094a7200609a00acdd93f02000a03a21e75f01a28c6fd01f8459df6a30000bf65c0599629c10339a0)
]
private lemma bv : (qH (List.range' 293 6) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bv⟩).1=true:=by decide +kernel
private def d_bf : List (Nat × Nat):=[
 (64,0x81b75d7902067e51e670d2336cd2477ec5691dc85666d4c90221be014bd468d022b431de0806fd24772e233db6e2880a6f707b0006fc0ab65701fb8e02c01c6ee08ea3c27a79c01681b75d85c2067e51e670d2336cd2477ec5691dc85666d4c9),(64,0x8459a104801426c69465a18f6ed6780258457e800672b03002483b2e100672122119d222bf1012b4620070f86c846c390221be014bd468d022b431de0806fd24772e233db6e2880a6f707b0006fc0ab65701fb8e02c01c6ee08ea3c27a79c016),(64,0xb4620070f86c846c39db89cd00a6a76ae01a226016c506af7e11feaff01265212e0e28520166bde096ec21585922973e66f6ca0060026c90220f4060080014668a56b002606fd2637dc2057086ca15089565e65ad3ad39023b7f791069678025),(64,0xe096ec21585922973e66f6ca0060026c90220f4060080014668a56b002606fd2637dc2057086ca15089565e65ad3ad39023b7f7910696780258459a104801426c69465a18f6ed6780258457e800672b03002483b2e100672122119d222bf1012),(64,0x2416cd08cc0364c03f0000e9ded87cc6201a6a90096b318978b78b657a896bcb8e03802207a1e464965a0878712826ad01e7b62456cd2458b423cc728ee90f6c1461c39db89cd00a6a700a1e879900e6af7e11feaff01265212e0e28520166bd),(64,0x757065bb2105a2f0376696f403400e07e1e464965a0777b791600e7b6ad62358b41e689d41d82ec39c34a3a73d65e127d8d87ca89d64040cd3bc480cc390086a76a5ac16ec205859219966002140c73c738950020e29ca0ead730e2bf725572e),
 (64,0x300187030dd2827000067d24a900c25895c00825068c4c90061989eb64c00d8340af68b79105178bb6da400381211e270d22f6cd2437ec2e1827c34a3a73d65e127d8d87ca89d64040a607b7916bc480cc3900ca907d16af00c6a700a84e6be),(64,0xbf27dc1e788e0becfd664dfb7d170301002c91200a2507e900d66c6d50d168b7910699dfa55b0468700603c0206a9701121d8d87ca89d640400082766ae2000000606970180160e0db97e1218aff014272694d3997717f6eda5b65e82000d679),(64,0x1c00746e801c27064501e1aa0ca00c9d200a649003004668655d9b0a768b0010630a4812dd5a1200604001c1aa0ca6792900080bd26edef0246710121da0788dc28679c2487f201a76725cdb32787001210cab4f218b122e11e0856add827a4d),(64,0x67d026b431e20806fd24d7dc1ef88e0c6cfd8a769e7d3014dfb7d18360086640d004006008001466802401603002297d00e12612ca136ca27c77c122130d5400286020100825e95c00619e9eb6b382006fd18bebbe3a9603402884301801a000),(64,0x2684324868301e67a01d7270000e9b7f87cbbb77124aa1c736ce90bd248c7201202423e6491e07f627679c00c7a007195ba216696aa6588a95698f3cd680ca09c34a3a73d65e127d8d87ca89d64040a607b70168a9bc480ca09a4d0d6b2f20e),(64,0x21e04277c6d804821e77c01488966e0f064209e00003002c028268c9224c0346ca0100f01860104a928c79c28870002883b00e721221022b4601c6a74652e1222bf182131de389fda09c34a3a00a6b9ada2396cdad60197270000e9ded87cc62),
 (64,0x96794b0760760fc65fd4c70200806cdf365f08275800be1c02b68b0009490c19ae7650016de73703402265266800a02ad9d17e06269501202c0207c800964ae1c02b68b00017f9ae7650016de7377c286068a02a1c006200067b0246c2654002),(64,0xe9ded87cc627b28f366217378b78b657a896bcb8e038006086bf46bebc87806aa6d8250c7de1cbc514778b78b65700367800d6790341211e270d22f6cd2437ec6800b9569c376af0149cd00e6a70146af26e6dc6bd0166bdb117dc1fd88e0d4),(64,0x36ac6036ac603621275f00612207ec417226ba00b7db1790000919a7657a8964ac4b03c01807a1e400c75a02f65c0f90000919a765701b64ac4b038e2d0001a285800a6c2b76569216bf16c1461a0964c23f72e22b6887d1e2801464c029000),(64,0x23672ed04ba904bc23058d00b8a09d9bab9b058d0575304167806764ec0e7a36bcb8e04c01a83b00881c07195b786760c80a8fcc68d865e12bd8d87ca89d6404001281c07b871a39d682398d0ac3ac4d830086a76a5a7800a6bdada2396cdb3e),(64,0xc640000936709416b1a30716b0b00a7b60d1c1365dcd9692c7fc101ce9a2cd1c3d8ccada251664649ad6d04ba904bc23058d00b8a09d9bab9b058d0575304167806764ec0e7a36bcb8e04c01a83b00881c07195b786760c80d838ccada9ef6cf),(64,0x937c86655125d8d7248229617ad64003c01e81c045b4c2826ad01079e245db6ac3ad90350147f1821075ac4a8f0000c9c13038c640000936709416b1a30716b0b00a7b60d1670941a50640a6a65dcd9692c7fc101ce9a2cd1c3d0000c9c13038),
 (64,0xb574410146bd1b982107571131d00ab4684664cd9b09367065c0356a270b6b1021716b0c1210000c9c13038c640000936709416b1a30716b0b00a7b60d1c1365dcd97d16c2565c10b95cd18fecc6acb0d5c1303826e6510d9c13a0dd3e25d7ba),(64,0x7ef00a0f807a0b27ff0647b813817600c0486c33212aa00488810c1740140142a89b300429a6981bc79f002da820102872122102c6c29026b324566c79364a00c02403483b01e0dc18a64965a0e5c38286700008d2d25fcfa0206a742101c7f1),(64,0x9a2cd164c0218c46b2035a5b70b02578903812100cd21e2cdfce130106afacb0d5c1303894a0d2c6d0b484204e683dbc6bd09e03c00e0f202664104e6c00282766510e1670941a50640a6a75e8ad6557011990000cd00197701803a6f30062ac),(64,0xc86655125d8d7248229617ad64003c01e81c0878712826ad01079e245db6ac3ad90350147f1821075ac4d8300012383ac64d8ec6200a6b9124c18645cd9692c7fc101ce9a2cd1a0900012383ac64d8ec6200a7b612b83a008cd9692c7fc101ce),(64,0x1ce9a2cd1a0900012383ac64d8ec6200a7b612b83a008cd9692c7fc101ce9a2cd164c0218c46b2035a5b70b02578903812100012383ac64d8ec6200a7b612b83a008cd97d16c2565c10b95cd18fecc6acb12f83a26e651133ca0d3e25d7ba937),(64,0xcd97d16c2565c10b95cd1a9ccc6acb12f83a26e651133ca0d3e25d7ba937c86655125d8d7248229617ad64003c01e81c045b4c2826ad01079e245db6ac3ad90350147f1821075ac4d8300012383ac64d8ec6200a6b9124c18645cd9692c7fc10),
 (64,0x75700d6a26b70410000d96d100b65703396199fac90500007ef03064b06668100601200201a03c02c83b01a7bd00364c03bb19a9927e6ad56907417890007c67a253cfa0146a74210107f1711075d8300012383ac64d8ec6200a7b612b83a008),(64,0x6466025369e014ad5301e2f2fd9fda0900012383ac64d8ec6200a6b9124c18645cd9692c7fc101ce9a2cd1a0989b84e12b83aacb12fca02686fd25f72e24b6cd096b9467a71c00d0020336b703b64c01765c067c0e01f66c6bc64a66805075a),(64,0x2fb04997b0c0167c869b87212765c03d6a2962678007c54e12b0b020074cf11fe79901a2646ae13e0daaff02865200e0042146f585e2826ae2508f903001ac597360066c903c64b0d202802ec8102a83b028b4627e700e2e01aa2c0ca134842),(22,0xdb8a908626af0c600412e84206494d24298c65566201167c6a300010366973ea2f)
]
private lemma bf : (qH (List.range' 299 1) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bf⟩).1=true:=by decide +kernel
private def d_bP : List (Nat × Nat):=[
 (64,0x2537a4a781999fda09a4d861dfb7d12686fd2597dc1fb88e0d2cfd65e65aa320d10000a38c39df79467c68700603801c81b69b1e7b44aa825495c2e10061949eb6d1655655d9b0a70000bf77f6780277890301211160f4e232497a4783199827),(64,0x6f719ba9700826a6ae03eb2abf52436887d17415650167f10126b95858d80751180f4e2324b7a40046bd1998fec376af64c2597dc1fb88e0d29676ba71c07bd18bebbe3a9688f7bd1487562807000167c800364c1f1b6f01aa2c2e11200f4e23),(64,0x69821eaff00c27e6ae04e7c7016681006a1c03403401ac597366c900604064b0d202828e79c02e83b02aa2c282700024b46e2e1280f284204c66025b7a4b9d1bd0106bd1b9e389fda9c6b319ba9726c65169b03300016777f952a400300147b6),(46,0xc377f80dc7c194d6a7124a6284204c01c012c15662d9b18100007b643678007c546487890380122686fda4e7201c766cc8e02002465200e1fe79901e2646ae14c7560266f3)
]
private lemma bP : (qH (List.range' 300 23) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bP⟩).1=true:=by decide +kernel
private def d_gV : List (Nat × Nat):=[
 (64,0x26077327079d18875626e74427eaa326203a69227c98a12103200026fb6926eabb236c8a0a37b7234a6621470d2616cd2757ec252a37143c362508ed23079d2059112310466da0102b927877018991e2767a723477a209881232d20cd8569059),(64,0x65503b66c66c65e01f6470556570570007200c18a3a9605c2f06450750620c4c032886865a90000cc2326490996782316ea0145c95ed052da928c7e50282c400829c778056b5e2ac7f206285f2de6b62d66510e8a3c2d400460d2628081389f2),(64,0x2765e01f6480547c904bbf604f7868c369d01730a6e70280c6abf01c005067a548c1250afd2b6e0c04c06200c2700102f665d1992a668602a0522886e12a46865852cc67d03000604e01213600012e0140202ca67d2fd2f264566c6d5655655),(64,0xf40022286d806209822276a92d060a9e16a068b5c03e02c08606017e0680060f0c9908e2b069900b75a01577ebde7d8791e0f04d8e68a20047816900026f70d564ee01dae0ece3601001e2ee76a0e8bc309e27caca03901266966c64e00264c),(64,0x2720646e025607c6c72d000460d1fa76f004b5f00cced5a90042b66460516787ed6ddced5c92b60045e9002098a8002ccee02a2c4008028a530262d800804c29297f02a0e8a3c0042fe6ae0cc23200c04e06226c69200e32a00830c97a340001),(64,0x108a3c2f400460d03a2947e91589f226c07c6c703029898c1a875627a0646e002629c8571f88f528893601c2b06ae088a802d2a3829801601a01402429468c69f00429801a01601802829868a8890041ea0cca5902c29c672d532988de28e936),
 (64,0xbcbc5213600012e01402007e29868a2fd0762b069465565569b03f9da66c66c65e01f647055657057e210a98a3a960600742b000807505eb5f066ced5ed072da9064294c7d0282e400805c298ac2076b5e05429c95c02c2d00082fe6b62f6651),(64,0x100e360100782a876a0fcbc30b227caca031a556697cf03b64c02765e97805b7c904bbf604f7868a26aa01631e6e70280daabf01c00506700c33e008094ced56504008200c27001009229c672199084ced01e0722886e1082ced58508029868a),(64,0x282ee0080262f8d0708226c69200e33e00832097a3540011080022286d80560b822276a03002410a000a920080600a40000601ca6b0007104c9903005e2a2aca00b75a0636b30537d8791e0f04d66c7338a200478169000267a0e964ee01dae),(64,0x227881250d200048602008aa27a65108ca3cc4760d20680800365edf67277e3b702047731e408069469b8d51e2a67b4a85bd4565a69b22fa126876ba22f8bc64769b22fa1268701c0387210082906962b89a0b5f02e2d000802c9a302a2e4008),(64,0x28c00465e1a191e25677a22b881254d2028a7a70186c32008aa27a65108ca3cc4760d20680800365edf67277e3b702047731e408069469b8031e2a67b4a00627c6466be00b64c029bf61037866e8ab16406c50402967701a791e2947a725277a),(64,0x1e388e0bacfd64c2417970dcd730d4bf724772e24b66464922f6cd655bc81696470516696aada71d67d5068c500c60081040000200646ba007647bc81696470676aa024e187f34691fc6844658ee2e100627c712004c3f06200016a068018024),
 (64,0x2468562c065112c9f22bee0b26479d17c75626274427265d00c24e03a69227098a0001cc8011d076f12121270d25f6cd2737ec28a77019b91e2887a724677a21b859247032c740047211f46865a91ec70d003c121eaa67cd856905964c2417dc),(64,0x79493065e02565e065bb60b97866e8ab1a380020442806865852c065d02004427e69202004429000c1b92ce64500a06c25475f2cc6450750081021d864904d99d1d7010afd48579405a89d1e801425c8aa4a904428c0082d26b624870d0dca3c),(64,0x6c25476a03002281407600006200012804a77c6490b164ee01dae0c8e3601008e25a76a0c4bc307c27aaca66200f65c03b9ea79105b6b20336e882b00e2e66e731c00105764a00206a28aafd292e0c6d208600c25a7f02ea64505528270d01f),(64,0x7806aa6ddda94852a20044a5006ceb0321cc8010182c200803c2827d3026118008058759a590122cc00800c9a301a2f27ef3060082e897a31c0010dee3507e2640360030380060e800216804a03600705407800e0521ca6b00070ccc99038),(64,0x9f22cee0b02828498c18c75625e0646e001e2888571dc8f526c93601429c6ae27a8f901827ccef0caa3c2baa3822007492a98228468a69f004220074008a59024288672d5327c8de2729362560646e02b8e0b21c7a21de76f0042a26467570a1),(64,0x7866e8ab1a3800204407027c69658506828867201c05427e69201c05429000c1b905e29c69f08025475f05cceb07501a0640861e801005427cb1503e2aa008046da94a902c2b40082e26b603c27c7450ec1ca6b067a0ec1e800c60d2d065113c),
 (64,0x12804a77c6490bd64ee01dae0d4e3601009a25a76a0d0bc308827aaca66269bbc575d0c7791e0f07772766c64882b0102f26e7328001057a54076038250afd08227c6965650182fe00807aceb05507227c74501779a04f65e02565e065bb60b9),(64,0x72e22f8bc64769b22fa1268794b72100828068c2a4dd62b4bd6b600162dc00801a2fe7ef3120082f497a3280010eae350462ac01276a0300140ee00216893f00805008800e0521ca6b00070d8c9903008025476a03801605a004076000062000),(64,0x70d23b6cd24f7ec1e408069469b8031e2a67b4a6507dbab4e1010f6d29bee0e03427081365edf68e67da02494a4c9a3f69b8036d35c9b4a6507dbab4e109230c56d2d5a27081365edf68e67da02494a4c9a3f69b8d56d35c9b4a650a4464c243),(64,0xe109230c56d2d5a27081365edf67277e3b7094a4c9a3f69b8d56d35c9b4a6500062906fd02765e69b055bf61299bee0ea0d29000822c7e528e6510fa9f228ce0b23279d00365e07d77e00012d7276696f4028230744210c8a07d87120ea661ee),(64,0x3427081365edf67277e3b7094a4c9a3f69b8036d35c9b4a6507dbab4e1010f6d29bee0e03427081365edf67277e3b7094a4c9a3f69b8d56d35c9b4a65065e06bcb404db5104026c77017d91e26a7a7006c151fda716ca6bd175d826507dbab4),(64,0x650a440021888101909c0188d5c2497dc13aae813a89573879724d6cc67a1eb77e7976550cf000103845647971a511f27d5050c501240080c200002004c94b0041f200006e01400a671c9532521867d321425b776507dbab4e1010f6d29bee0e),
 (24,0x6507dbab4e1010f6d29bee0e03427081365edf67277e3b7094a4c9a3f69b8d56d35c9b4a)
]
private lemma gV : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 9 7 (((qg 0 6 8 zR&&&rev3)>>>7)>>>0)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 8 rev2 ci0) ⟨[],0,0,d_gV⟩).1=true:=by decide +kernel
private def d_gZ : List (Nat × Nat):=[
 (64,0x2c489228265d00a26003a69228098a4ed12103000026b6da010254b12264aa329669825c66300c17514e0e004c66f01c25aabb28c77008f7b728aa6520070d24d6cd2617ec23ea3712fc3623c8ed21c79d1f191121d0466da0102b9cd819d059),(64,0x2f064501a00205c03cac001a01c2ee64507501605c2746e12866865a90080c22326490976782316ea0145c900c16a17e00c15e1348523415ed05cb5e2ec6ad36506485f2a67f20241de8012d86b62d000401e29097f2ce00460d2c665118c756),(64,0x65e08f78bbf60e77e300c64088c3126e703200e0b622a02000504704e05c00c2840102bee0c6d204004403825c0142fe65d1992ae686c682746e1c6829200c5852d467d03e0642686b42d267d2fd2e265d06a04c1160e20520100182e065d1b9),(64,0x31497a3480010fc0022286d807009222276a07001c06805c16c0820063480010420b622a7ae0982ae69900b75a97800f0466680a768f05a64704d8e68a200665169000267a0dd64ee01dae0f4e360100282ec76a0f0bc30ba268aca04b6db663),(64,0xb5f5a90042be64664d7fe7ed6ddb5f5c92be0045e92ba00436100429268c4ed004294018679092a80022b5f0202c8008038298db302418c7560340d61e08e0b6004429097f01c0a22329a42e800800c2f40080120c223200c01a31e7ef332008),(64,0x3e2b46461609f2112a792ea6511b07562e889203029a8572008f52909360262ae6ae090a802daa382a001601a0140282b46ae14c9f22e20048890041f20cca5903629a672d532a08de2969362e08920fca792d800460d20276f0042c600800c),
 (64,0x64e65e0356780f10007200997e36bc00889c64604408829a6721b90802aece805603603cac001a02007e2ae00807505e2c6008066b5f5ed026dac31e6ad02e1b075605acee36509285f05e29a95c02c2d80083066b62fe651110a3c2fc00460d),(64,0x4b00002977e65e08f78bbf60e77e300c64088c3306e70320e2abf01c00504703a08e00c28401009eb5f5656d203007203825c0140a629a67219908eb5f02808e2746e108cb5f585088cee02e0922686b4086cee2fd08a29a85701567803f724),(64,0x30000801a33c7ef35000833297a36600111a0022286d80600c022276ac5b112000a92008366001116c9903a05e2aaaca00b75a06d6b3bc50a7791e0f04d66c7338a200478169000267a0fb64ee01dae112e360100822b076a10ebc30d8268aca),(64,0x2350466da0102b91fa70d0157cf8d51f8a679027cf06379a153c6992e916ba86f78d51e68aace0ca223f7f7b16a440021888101909c0188d5c27f6f603672100e29668a2bc95028e6962c09a02c600802e2d800802c2e200802adab028dac026),(64,0x8571dc8f526c9360062aa77cda81de7516fc7e101200a02069703ab7500404e92a03e06600002e7720541212a2004648b396620216f968b818b71786d0373e6996c96516510642a0a6502602ca802986b6256a37147c362548ed23479d209911),(64,0xcd8059b16b4b01882871c6f7063000169c69b706de7db6620238f30bbb717869e07276c9d357762be7ef2c87120287e101200a02069703ab75054b7506600002e05204c01218c75602a292ac203a292b0529695c2c665118c7562c4892010296),
 (64,0x1d876f6bca1f66cdc868bd3304f64c7fe0a565702f73e6c9648737058121026030a8029c6b625aa3714bc362588ed23879d20d9112390466da0102b91fe70d015c1200c014af95c971d07165e16765706372b005687034a39965003c121ea8aa),(64,0x169c69b706de7db6620278f30bbb717869e07276c9d357762b87ef2c2e1402ba1f66cdc868b73378b64c0bd65702f73eb9f05001218675602a28cac203097c02229095c2c06511867562be8920102908571d68f52669360062a46ae29e008),(64,0x64c7fe0a565702f73e6c9648737058121026030a8029c6b625aa3714bc362588ed23879d20d9112390466da0102b91fe70d015c1200c014af95c971d07165e16765706372b005687034a39965003c121ea8aacd8059b16d90d4500764a678063),(64,0xbbb717869e07276c9d357762b87ef2c2e1402ba1f66cdc868b73378b64c0bd65702f73eb9f05001218675602a28cac203097c02229095c2c06511867562be8920102908571d68f52669360062a46ae29e0081d876f6bca1f66cdc868bd3304f),(64,0x2b689227465d00c25003a69227298a0001ce8011d276f12122cc8a0997b722aa6620a70d2576cd26b7ec0048602006865a91f80806940230008031f6a678ac00022375524f7f78eeb77d90d4500764a678063000169c69b706de7db6620278f3),(64,0xcf62e064505527868601e03a27e6e12766865852b665d04e03c1160e20520100182b465d1b92c464500205e26075f2c264507500ca5325a8aaa5502a0fe00818e01426a7e524a68602a2060788dc24885625880812e9f22567732b865117e756),
 (64,0x3120010c2c9903005e26076a03800e04000408200006200212604a77c64909b845e01dae0bee3601007826676a0babc307a272aca66269b04d9e00000d379105b6b20336e882b00e2dc6e7312001033a5406802425cafd288e0c6d2070000275),(64,0x8f900e27ecef2187f601228268c00a1209f22b6a3823406095001801a28a672d532748de26a9362b48922306e62147a21d676f2a400436100629e0080102c47efa5301a2e87ef2fc0082de97a3120010d4e3507226603600303000c0ee91a008),(64,0x27ecef04827e6e105227e6965850142d400804a27eb1501c02a10818e010042282c7d01e1847560342a400836503227e74523a7f62387a20282827e913417486913418e00c4c92be6511847562bc89201428a8571d48f526493600a29e6ae272),(64,0x91a0083040010b4abf01c6c006c26076a01c01604600408200006200212604a77c64908d845e01dae0b0e3600807226676a0acbc306c272aca025cde02765e09978bbf60e77e300c64088c2ce6e7304001033695062282afd05c27e696565054),(64,0x8338d526e79c00a6a921968e0088a0b41a440021888101909c0188d5c2497dc1eb91113a8957387971d79c30e41646c8ac172e23b6cd086c0300686000828668a2a6b012c0bd6af70162d4712dac2d097a3040010c6e3502a2a4a1c6c00140f4),(64,0xc56f9bd200403828089271d07395b65765505b72b00568788f8a900e7a083380326e79c00a6a921968e0088a0b419cf7b671c833c3c6b369b0196780a36d510d6f97e367ce0e038282651c010008d528095e71d019df5de592e01c8a900e7a0),
 (64,0x81365e06977e00012d6a36f402426e892a3f0698716d3485c072276cd23b7ec9cf7b671c833c3c65e82069b0116d10bbbb60c5cde04f64800e004038296651029cde80329495e03023e01a664d2e0f818e00c4c928281375a8330bf6b303b000),(64,0x246a923368e0228a000c79e14c89500e6c22dd19d8746c22fd6d33619c4cdc160a8a9cf7b671c833c3c75a8330bbbb60c56f9d5a71d019df5de592ee2d00e7a08338d526e79c00a6a921968e0088a0b417db06977ee100cd6d2d42a94034270),(64,0x8420626977022646fd25b67f22568e180da219a81021185919a81071c08d8a30009790c370b01dd41813a3804875a0256a268bb1c04b70b01773e8ae04c9026b30e70001256470356696486c9001a6a03802c6c23650287a003300080328879c),(64,0x81364068704875a0256a268bb1c04b70b01773e8ae04cc546b30db0001256470356696486c9001a6a03802c6c23650287a003300080328879c0246a923368e0228a000c79e14c89500e6c22dd19d8746c22fd6d3361b41b28e2f73d070c6d0f6),(64,0x21968e0088a0b4165e02da5b79104f6e8a5cd29678033813a380480107b665a8208031d4d270066a921568e6a4031d82b28e2f73d070c6d0f68420626977022646fd25b67f22568e180da219a81021185919a81071c08d8a300010b70b01dd41),(26,0x9cf7b671c833c3c75a8330bbbb60c56f9d5a71d019df5de592ee2d00e7a08338d526e79c00a6a9)
]
private lemma gZ : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 7 16 (((qg 0 6 8 zR&&&rev3)>>>7)>>>9)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 8 rev2 ci0) ⟨[],0,0,d_gZ⟩).1=true:=by decide +kernel
private def d_gT : List (Nat × Nat):=[
 (64,0x6fd02b65e07d78bbf60e7d42a94a0dcec25c7782a665116c7562a4892262aa324603a69226098a12123a67d0060e41826c0014238b13088ccb218bf327a77007d7b7278a651ee70d23b6cd24f7ec22ca3711dc3622a8ed20a79d1df88e208e0a),(64,0x7562bc89201e2808571d48f52649360142946ae064a802aea3827401601a01401629a6ae1209f22b60048890041c60cca59024280672d5325c01688f26a9362b48920d0a792ac00460d1d676f03213ed5200a27c68a32100427868c4ed0062a8),(64,0x2986b6256a37147c362548ed23479d20988e232e0a1fa70d0157cf8d51f8a679027cf06379a153c6992e916ba86f78d51e68aace0ca223f7f7b1664c265a1901228e7122c06fd04365e07d78bbf60e7d42a94a0d2c08042a00083652be651184),(64,0x6600002c9e5050030292bd629695c0102968571dc8f526c9360062aa77cda81de7516fc7e101200a02069703ab7500404e92a03e06600002e7720541212a2004648b396620216f9bde64c071b71786d0366369500a65105c2a0a6502602ca80),(64,0xe0a1fe70d015c1200c014af95c971d07165e16765706372b005687034a39965003c121ea8aacd8059b16b4b01882871c6f7063000169c69b706de7db6620238f30bbb717869e07276c9d3504c006b5f01e7e101200a02069703ab75020032b75),(64,0x73367c7e364c0bd65702d647035b9f05402697c01829095c0102908571d68f52669360062a46ae29e0081d876f6bca1f66cdc868bd3304f64c7fe0a565702f73e6c9648737058121026030a8029c6b625aa3714bc362588ed23879d20d88e236),
 (64,0x8ed23879d20d88e236e0a1fe70d015c121fca676476f706765e16765706372b005687034a39965003c121ea8aacd8059b16d90d4500764a678063000169c69b706de7db6620278f30bbb717869e07276c9d3504c0062b8646021a1f66cdc868b),(64,0x2b8646021a1f66cdc868b73367c7e364c0bd65702d647035b9f05402697c01829095c0102908571d68f52669360062a46ae29e0081d876f002dce01200401e03ab7500404e92a0a464102e038cf9050121026030a8029c6b625aa3714bc36258),(64,0x24877829265115875629089224eaa323203a69224c98a12122667d0060d01826c0014224b13074ccb204bf31fcc8a0697b71faa66c072276cd23b7ecd90d4500764a678063000169c69b706de7db6620278f30bbb717869e07276c9d3504c006),(64,0x8571ba8f524a93600e2806ae2588f9012260cef1fe7f601626468c00a1069f229ca3821a060950dc626c672d5324201688f25093629a8922166e61fa7a21bc76f0061061767ad26868a3210062946fd02b65e06978bbf60e7d42a94a0d294008),(64,0x34c151b08f524093602a6a900375a8720cb6b704de2001f72464403c1b276f71d01ddf5de592e0208a9d758d5d981fe06400831db418a76cc7d327a7122a66fd03d65e06978bbf60e7d42a94a0d2a6804cea3652a465116a7562a289201826c),(64,0x95b65765505b72b005687dca8a9d75803d981fe06400831db41b28e2f00a24298c71c872c3c0102927ef29c646a320258f301d67815777ee2003f6440382b4651043cdf8d52b295e00cceb0446c236500e292008046a2c29a651160756298892),
 (64,0x7ef29c64600b00675869b01d6780a300204678605c6f964e04c0040402b4651043cdf8032b295e00cceb0446c236500e292008046a2c29a651160756298892034c151b08f524093602a6a900375a8720cb6b704de2001f72464403c1b276fdeb),(64,0xd4793a17880dac17dc1f191111aca46ba6550e30000fd66b64c05fa7d034737060df365f08275869b1dda6c04564e8ae03478106a0760fc65fd4c7ee0da9f2b9d4690106a74652e10591fa06400831d922b28e2f00a24298c71c872c3c010292),(64,0x72b00a0d806205a00806c7d570c03025a98a00200a0d806206cbc606a02028c6b624a03868575a0330000f16d106d8a36f97e364800689c64604024865d1b901667122867d2dd1f00806947018031eea677e700021b7552477f7b770087f86af),(64,0x21888101909c018893b006110ca46ba13a895004110ca46ba71c0330000f96ed8a380b033bbe04072b00a0d806206cbc606abcb2ac6fd03765e701055ab5bb60dfbd2004a0ddaa2b26ad2408081169f223e7732a065116675629e89225c65d),(64,0xab170b6b1a460500001a88f502aa2c981a1f68b67065c09d70b6b1a46050000a1475fc90d75803d980599c4cdc160a8a9cf7b671c833c3c75a8330bbbb60c56f9d5a71d019df5de592ee2d00e7a08338d526e79c00a6a921968e0088a0b41a44),(64,0x655649060a5566ca1f68b6b20abab170b6b1a460500001a88f502aa2c981a1f68b67065c09d70b6b1a46050000a1475fc90d75803d98059b41b28d4793a178d4501165e0357ce84f84004b7d07cc01f66c651655649060a5565edd068b6b20ab),
 (64,0x2840045e900425c68c4ed64e71d07378b9c105d6470e7d4264600394e04028a651150756288892246aa322a03a69224498a1212707700737b794a4851e470d2316cd2457ecb4ab28d4793a178d4501165e0357ce84f84004b7d07cc01f66c651),(64,0x33bbe0500062a864601b64c01965e0196780f5b5409565703764867e044004cec2ae6b602c88b64700b64c01965e83310dd3308f65701f66c6bcc4967e0501d276f01c27e6982940080baa7901e8362926ad0042846460278f37ed6dd94c5c9),(64,0x1200401e0eeb8872202c000030a80e30965003c121ea8aacd8059b16d90d457a3cdf6fc0ed657033e2503498164c9780f58c46e5b52030a80e309650036788d51ea8aacd8059b1600e2586962866516550197db00f6780978ce7d7000027657),(64,0x1229fc65e02d000097d6387c033bbe7227b665a8208031d4d270066a921568e6a40310b60001229fcd9080d006a590f6b880329a47ee01200401e0eeb8872202c000030a80e30965003c121ea8aacd8059b16d9080d006a590f6b880329a47ee),(64,0x1e2a67b4ab28d4793a1789c66f71218c4dc59a7e25038950dce0eeb8872202c000a1475fc90d75803d980599c40b60001229fcb28d4721d7552197556556f71218c4dc59a7e25038981a1fb7f8c46e5b52a1475fc90d758d5d980599c40b6000),(64,0x1218c4dc59a7e25038981a1fb7f8c46e5b52a1475fc90d75803d980599c4cdc160a8ab28d4721d7552197556556f71218c4dc59a7e25038981a1fb7f8c46e5b52a1475fc90d758d5d98059b4165ea4e097d6387c033bbe0401e408069469b803),
 (64,0xf764364c05fa7d03000a6afd2667f22168e17c9c60e36b7049d34bbc040008066df365f00407c9901e1a6c04564e8ae0347c90e36b7049d34bbc04464c1ef68f89ca6a6dd70346900a6f34650590086af2fd6c1461922b28d4793a1789c66f7),(64,0x962bbcaa2bf56f70e3be0962bbcaa2d2c22b68e002836079016987d69068176be7660247cfae3b4450046a7441922b28d4721d7552197556556f71218c4dc59a7e25038981a1fb7f8c46e5b52a1475fc90d758d5d98059b410086a7b1a0736b2),(17,0x64004170be794b84e6620e3be0962bbc03c27065169b0e3be0)
]
private lemma gT : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 22 23 (((qg 0 6 8 zR&&&rev3)>>>7)>>>16)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 8 rev2 ci0) ⟨[],0,0,d_gT⟩).1=true:=by decide +kernel
private lemma bw : ∀ x ∈ List.range' 323 1,q0Ok zg zR qm yQ yP x:=
  q0Ok_single rfl rfl rfl (allOk_zP3 rfl rfl rfl rfl rfl rfl (allOk_of_qH gV) (allOk_of_qH gZ) (allOk_of_qH gT))
private lemma bl : (qH (List.range' 324 7) (q0 zg zR qm yQ yP) ⟨[],0,0,[]⟩).1=true:=by decide +kernel
private def d_gR : List (Nat × Nat):=[
 (64,0x2488562c29502927d32c0e0b0061dc8011e676f3a912123ada5ceb2386843fd0a0ccb230bf3c3e265b69258abb268c4828269826067c00c031194bac25e6450111f670d2436cd2577ec26e77017f91e26c7a722a77a1ff85922b032c74569059),(64,0x26eafd28ce0c28470d01f6de64605d64a7db0656bc0540aa7866e864004800464900204c2826865852c265d02006226269202006227400c1b9004dab2706865a926868603a2160768dc266a67010a5325e8aa4a90627212d46b624a70d0dea3c),(64,0x30300060ea00216804a03600704c07a00e0521ca6b00070c6c9902400a2c476a65e820207b0f86d00d00c66e316001000227b0f0007eb00577c2d676a0bebc309225e76a01204400810c00006005a07801c01403600b2e06e7316dc3695088),(64,0x2d6e0b23a7a22ce8661f876f0042bc6460437690007806aa6dd2bc0084852bc0044a52b800421d00429468a3a9004296db300c2ac8041dc8010182c400802e2927d30120ee1d800c0122ce7122ec7123080082e297a3160010d8e35068274036),(64,0x830470002ca532fc6b604628c7451061ca6b067a1061e800c60d2ea6511569f22e8e0b02c2b26461a6756158b972d66511f679f2d486601e2ac7121e8d922d000400e2948f902628ccef0e8a3c2d8a3823e074dc00282b2c922968de154b97),(64,0xc82546b43389b302e08a00c2660100762b800819907a28c74500d6de67a08564a7db0650020540aa78664eac504800464900205007828c6965850642b800801a08a2626920622b80081b901cdac06628cb150462c400804e2bc0084a90202e2),
 (64,0x56504432a0080c228c6965a90ba28c01e6790b628c6e12d0d2701c03606a29c0100a02bc00842100e3460080a8daa0550902bc6ae0362ee6c808e2bc008441096daa6470278f303f6e866c68be210f1b0f7246bc00e00603c094daa07533a72b),(64,0xa200e0521ca6b0007130c990100542f8aca66204500023fb0f86d00d00c66e380001000291b0f0007eb005b0c30e76a128bc30fc25eaca02573e0000298c38c4791e0f07772766c64882b01034a6e73800017010490020aa26eafd0ca28c696),(64,0x22f8bc64769b22fa1268701c64c26f66602c2666fd27da1900e2986722ba95029068c2bedd6a530222e2bd8dab01edac03008a2620106923467ef35071236a00804e32a00834c97a380001142e350842c601276a06601c10800216893f00808e),(64,0x9026b306177e00010f6436786550156696d26d500364100d004048121a3f17791e6d30b9c77859223032c74738666008b5b05ca9e10e01805401402826e72bb5b05c16e06a01801c8214c96d3006008b3f6a55c916ebac65b011a4464c24372e),(64,0x8712127e51f270d23f6cd2537ec26a77017b91e7110b9d621fb859227032c7466d4c9a5565e66206177e00010f6436786550157e36bc64100d00404000624ecef08aa3c27a8137db66206100016d6470376db6bc695a54004038c474c91dc7a2),(64,0x1da79f2b886602028e6462768f91dc76f01626e7450441c8074dc020c7a2006294008010bcf114b9700427668a3a999f98165e00b64c97803b6780a300e0406787ead0301c99f640a6a00206012171d0818a279a111b748e428670002281b081),
 (64,0x46af3a97850481126e302a8769340c600012804e6c001882871c0818a2000127b746f40280062bcb052a864600798298165e00b64c05b67803b78600204c64e04e669d03645690002060020cec03a26eb1500019a12400c03227a95c2ba651),(64,0x8264500a03406017800008276b15e0081347362a40083452a49b303a26068575a0e36d106d65c04d6f96e86db0068126bc6980440386f32fd01685f0266cb42128a77019b91e2887a7018ac721b8810166c4175425b771ec89d46173d21d),(64,0xe3b1756c121dd8200e6bd7110126a70106a764c25d67f22775522368e00219c81021385919cd5c25d7dc14eae814e8950020f09ca0f8d730f09ca71c0eb6ed65c04d80b01d6dbb51044b620340600621140000820202a6b6200a0960be0080ae),(64,0xd96b1665e065cb401d6dbb51044a3f17791e6d30b9c77859223032c74b2b6a565e06fcb401d6dbb5104427077018191ed69a83201881e3b1756c121d7850481126e302a876934b2b6a565e06fcb401d6dbb5104427077018191ed69a83201881),(64,0x680186eb0162526e164c70101b6b39780f1ded7e3e2503803c67121ee0c2766456d500b64e65e0136780f1ded7e396167e04027464507520c686982b3f20aa670167032846ad020843020b3f1f88aa186baca6901126a77006d7b7711485),(64,0x6ae200000060697c552520166796c901a1de0460346d8146c7c09ea7927a8661a476f00424e68c4ed0068b901e06800417064101c04a6977028b923277822a79d14275622874427269025869a270866121b77b16c1764c26188a00c020062168),
 (64,0x70d2336cd2477ecb77d90da218c8101949c018cd5c24d7dc1ef91113e895006b5e02e06800417064101c04a697702b5e028252ac202025298c15211e893152c7c2826511a279f28086600c6cb006194d9227c00400e01822669701a01800e270),(64,0x2a2060788dc24885625868402021e0647e225677326679d17e7562647442ae00400c28c69a2ac8660001ce8011d276f12122cda528e6982248c300c3fd092ccb222bf324aaa3860248d201340e004c66f01c240abb208c8a75d790206a661e6),(64,0xf6950a825eafd29ce0c29468602e06a25a6e12926865852d265d0340721160e20640142d065d1b90042fc0082806865a92786860582080768dc276a670181b012400c1b00f28001fd018a532668aa06a78a2767e501ccee28677822124a686),(64,0x86266036003b000ee91a0083260010d6c990240122cc76a65e820217b0f86d00d00c66e326001000237b0f0007eb00577c2e676a0cebc30b224e01e72b0136e89db6696db65e75d0557658a26d505367073264e72b72b6900172f06e7326001),(64,0x27ecef21c7f601628268c00a23879901a2860166790026c92748de008178c7c2346e62187a22ac8661d676f2a400421d00629e8042b000803428c69a01e18e12400c01e2ba9a92c400801a2ce9a92d47122fc7123180082f297a3260010e8e35),(64,0x25a6e105a27e69658501c2d4a5d27eb1507478a04a282c7d0202c0d07286ac202cdaa2da6b603227e74523a7f62387a20282827e92487992466e601e28698c18411e893184c7c2b46511d479f2b286600a29e7121c6d922ae00400e2728f9012),
 (64,0x3700208e25eafd09a27e6965650322fe00809227e6965a908a27e01e67908627e6e1292d2700408a28e00c08028268c4210782827e902c2cc6c807628268c44106e28601667907c2746b42a606400834108686005e2a400819905c27ecef074),(64,0x1104e350682a401276a04a01c0f491a0083420010f2c990100382d6aca662033000213b0f86d00d00c66e342001000253b0f0007eb00500a0322e276a0eabc30ce24eaca05b83404b65e75d055ab56d50e57e300c64088c30c6e734200169b),(64,0x6f35416c15a5922a440021888101909c0188d5c2497dc1eb91113a89564c2656f664c26fa1900828a6722a6dd62acb052c0bd8af701e2d46460236d10657db0299130f1c696db7326c9ac565100605400631a71232c00803c2fe00830e97a342),(64,0x28acd0877b72049b4004d2d2456cd2458b4724000cd6b77e03b41b956a564c26788a00c0260161b46da06001876600c0260160b01026970066f502c01683602e8a92829a0026b3f28095e18cbac01c652011014acd0737b71f09b4a832318d0),(64,0x21e6e603a7f810c7c101c03e84e65504f6b20c3bebbe3a9603403029464618c75602e00015c13401036502a2906461dc8f5054c7802428c64627a01275f2b06b60467c82107f62a679c00429877ccea0408a92186e600015cc7c2908661ba76f),(64,0x47a7d7712a400804e8a804624298c16811e893168c7c2986511b879f2968660328431aad92292dce29869802801c0720040ca0a4641d4c0300222980080608a80222906461d48f504cc7801c28c64605821669701a0182a86b604484e220799),
 (64,0xd42a9403428cac500809804a17e648a5928aa6528269026869a28086612171d06dc3b220778ba806d871d51d96ca5b28a7873dd2667f22168e17cda219681020d859196d5c2577dc1f991114889501c6b901a6b90062a464603b6b2171657872),(64,0x607ecad7687b671c077c76d438e475a66202968b95a9846a26f9b1e03cdebc3bcb7cd300e7b6ad62358b41cc7a280cd9707817a8da1f280871c06dc76d438e46bc75a02b68b95a98464700d6696f973288c04486d69b06dab86d50b97946d2),(64,0xb9467a71c08bc76d438e475a97802968b95a9846a26f9b1e03c6476f70dbaba6576550436bc72bdb00300348a80267a008b7b72866ad0227b62496cd2498b48eeb771cc7a280cd828fca3ab8bd95dd09130b365ccb2044debc3bcb7cd3bc4b40),(61,0x8fca3ab8bd95dd09130b365ccb204471d0d1aba6576550436bc72bdb09058a8a607b7916bc4b4000607ecad7686b9d2667f22168e17cda219681020d85919693b002148ae8148ae8148895d267971e59c30eabf725d72e2496cd094)
]
private lemma gR : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 15 7 (((qg 0 6 16 zR&&&rev3)>>>7)>>>0)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 16 rev2 ci0) ⟨[],0,0,d_gR⟩).1=true:=by decide +kernel
private def d_gW : List (Nat × Nat):=[
 (64,0xcca7900428468c4ed00a1c480112164c00b64e65e01367804173367c66373378664702d647ce500469965165106001203ea802966b620c686982b3f20aa670167032846ad020843020b3f1f88aa186baca6901126a77006d7b7711485d96b16),(64,0x25a7d300628e9a907a00405a1146410827aeb5e29470023a79d152756238744282b6226269a2808664ed1210182366640101ea68652121279d1e788e210e0a2e1059c1764c26188a00c02006216800006898201a03a22669701a6d72a6804cea),(64,0xd18bebbe3a9603400e2ac6461827562ba700008cec02ca1103485f221000174c7c2a88661d276f00497c02abf52678b468b000cd629200431d28a65101a06a0040700580a4641068695012034288a65004d2e820125c3600285f1fdb5821d004),(64,0x65502379465e0256a268b0027fe03fe2103d6470657d002f67802300664864000605c00c2bc0082ca700018cec2c26b602629264618011e893180c7c2b06511d079f2ae8660302747121c2d922aa9a016e00a0d803aa1301c01a292e14057786),(64,0x79d15a75624074428a69027069a28886612100478a21068446527277075d790270a651e670d24b66400c1d00129805412e1059b16a44bf27dc1e7911110ca401c8a76646bb26067227cb6e25c68a294dce25469602225469601a2a87ef2bc69f),(64,0x14276700074ccb204bf31fcc8a0697b71faa66c072276cd23b7ecd9080d7387dc1eb911114ca494b27469f018064df3d0c016dbc1b280164801a75a01301265405903e67c66378bab564802c6f9724a126406510060600141b280129c6b6242),
 (64,0x8a92829a0026b3f28095e18cbac01c652011014acd0737b71f09b4a832318d06f35416c15a59228a7a1900e1427562827370100d005c0ea65d8232866c00d01826c00142849b3280866a5465e02791303d64707365c8d39930440060d01826c0),(64,0x7c820c7f62a279c00429477ca1103c8a92146e6000158c7c28c8661b676f024acd0837b72009b40049372416cd2418b486dcd62e171131de03b41b956a564c26788a00c0260161b46da06001876600c0260160b01026970066f502c01683602e),(64,0x79e16411e893164c7c2946511b479f29286602e8431a6d9228e9a015200a0d803aa1301c0286c30061087c101c03a84e65504f00075d0c3bebbe3a960340302906461887562c070002a28c6461d88f5050c7802428864627601275f2ac6b6042),(64,0xaa10de896ad546900c6a74652e16c131d922b28a7873d0106af8d895d7dc1f588e0cc9678636b90166b901a28c7ef2a069f65502365e75703368b0027fe03d6470730000a57d001764e67802168500874e2a00082ae70001828c0082a66b6034),(64,0x29042ab800200a05803e0246f964ec3f00e04071d06dc3b272700ba806d871d51d96ca50086af6a5c7b7dc1ed88e0c49676ba6550df0000fd69c065a7d030690060df365f08299002b6b70fd66b00265505da7d03c7c90df0000fd69c065a7d),(64,0x6637ce0456b365584f8cb6e2b6ca9405401ac780167a007b871a39d682398d0ac3ac4e03b4000607ecad7687b6d9566202968b95a9846a26f9b1e03cdebc3be3ecd300e7b6ad62358b41cc7a280cd9707817a8da1f280871c06dc76d438e475a),
 (64,0xa94054d00913061743ab16d56b16b1b6c6aa04cd057ce0456b365584f04b6d57ccb6ca94058010c7800c7a007195b786760c80e03b40a7873da3bacb71c0397ce04583765c8cb6e2b6ca9405075a0136a29130617430007ea80bb6c6aa048902),(64,0x6b7049d34bbc04075a02565c0616b704166b002a956d28ae05c6b302fb1904966b002928bbc04c7c90e36b7049d34bbc04464c1ef68f89ca6a6dd7034690066c24650596d3461b40a7873dada9ef6cf23672ed047ce04583765c04b6d57ccb6c),(64,0x67f22968e18480d65ed3a07d90977e0000d16f96ded41bbe04800826c6ae1dede86b00187b0cf11fc79901c7a0d390d37d70000db6639da82b030e3ee2d0067035ed059a3b60d19676f6d324182ec3d8fc00c6a773dd2667f22168e17c9c60e3),(64,0x7971ef9c30f49caa3204fb4d0367c82187992966ad64c04f68bb1ccb2b537570e1c3828c7000287b624f6cd24f8b44252e100879e1a285800a6c21998746c21b9e0380cc3d00ca907d16af00a12a75673d00a18879f00e97d2328f90126b9e09),(64,0x63b4c2a06ad02a8ad2638bc0287035410286c32b90328a028a95e5692e10089371aa8580126c2b7600a6c21b98215a571131de03b40a7873d0cac6d0b484204e6837022646fd25b67f22568e18080d64c2617dc15289500a122ca401c64c261),(64,0xc49e11b0c28c690038b3f0346520fa12e6da06401402a79e71c757055a20be283765c0637d06e20336bc8138c8058b390336a2a2095a8a26f96f99da64ab6600604471d7579770436b704d83765c067b92033961765009651050044c780407a0),
 (64,0x750033a8e0401210598fca7873d0d012007c00c26a6c06b926e6510d96b20b564364c04b97469003000c2646fd26367f22d75522968e00c12aca46ba15a89500a12aca401c64c26b72e2576cd08486510206492a02064c04d9e8e3a8a270bb6c),(64,0x18c79f00e8d92368f901223e7450116bc65e07790977e0000d16f96ded41bbe0480042706ae1dede86b001801a078cf11fc79901881c65a8330bd7d70000db6639da82b030e3ee2dad95ed01023e69660d19a76f71124196a6470bde3a8a270b),(64,0xc85061d34b0882b03c64864a00413465c05969c6b103900c64603c6b311f66968f68f69c05182b0347c913d65c061d34663e0da6aaa211e0140600bc014018b9d3250066c23210596d331d6c121dd97a4400c0789047d1246db212e7568d800a),(64,0x13bc85061d3466382b9a528264624768e00ea11079794a5b65c17db727e89d29a0028002cea3250206c232102698727e9b327a7a7074176be7660253cfab9d4450106a7441e3c1b96d331d6c121d9ceb2b6a5e2f73dd2667f22168e17c9c611f),(64,0x9ceb2b6a5e2fb8b0d16b20b564364c04b974690b5d6f3070004170be701c01284e6626620c56e8be0643be2b9f03c27c9500ea8962806516f70efbe0962bbc03c008d2e7fe0ef0000ffbe3a7da5127e6467fe03d65c16fa6c0438bb0386b3655),(40,0xcd7d7e1a05f643dc57e382b03cb1a0d100004fc8505f69364eb0882b040a830d500004fc8505f69364eb0882b040b3693ab2c0790089876c10b9)
]
private lemma gW : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 6 22 (((qg 0 6 16 zR&&&rev3)>>>7)>>>15)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 16 rev2 ci0) ⟨[],0,0,d_gW⟩).1=true:=by decide +kernel
private def d_gY : List (Nat × Nat):=[
 (64,0x64d00f65e0bf68f77e90c9626489a76bc685b0b006256db213e75627a8137db0bf7910e9c5a6696bcd3200a03827886620c70f71d02704804c68f77e00e05200002764367800701265e00364800a04c121a3f0697b76d3485c072276cd23b7ec),(64,0x81865c0a5be37650016d59bf03c294a65016274694143c3601478a1fd00888b01e7c8205a246da0102b9000a4ecd62120640082d9b5721d00219e0d26497011178c46e5c3f19e8012746b61210122366640101e46865210be18469e01820cb12),(64,0xa44bf269e018c7b6646bb25a672c4600c256db225668a01024e01e66424e745c860f968f77e90c9626489a76bc685b0b0302786ae1727562ae77000365e0f97910e9c5a6696bcd3200a0382ac86624070f02286003479e26b8b429600471d08f),(64,0x1a6a9c8603b65c03dd6387c0336bc8138c8048028acd0877b72049b40187c82458bc0166f35410188a027095e8ee2e16c15a50b60001229fc65e02d65c03dd63d297326bcd32b0c010acd06f7b71ec9b40067b622d6cd22d8b40b60001229fc),(64,0xd63d297326bcd32b0c014acd0737b71f09b4a832316cd2318b46b3cd60b60001229fcb956a5c7b7dc1ed91120100004969eda00de9ca0e6d730de8968a772e23d8bcc5478bcdf1c394e00a020b08000097d63d29732c49e11b0b27269001eb3f),(64,0x844d41bbe0440042706ae1dede86b001801a078cf11fc7990186c26981fc060950c55268694d398331178c467cb900300166c3221e3ee2dad95ed01023e69660d19a76f71124196a6470b9d63d29b08a8e03c121059b950067b66be03165c03d),
 (64,0xb1ccb2038a5464c1dd77f8bb0242847000207b62476cd2478b442565e1256ed8a39a7643b080068c8b531448950106af2dd19d05980cd97a4400c0789047d1246db212e7568d800a18c79f00e8d92368f901223e7450116bc65e07768b7910e9),(64,0x7a009d8712986ad02679e25b8bc024ac302e8a028695e8ee65e12d6ed8a39a7643b080068c8b5314c8950186af2dd19d059ac4e03b40d4793a178da219281019a9c0192d5c2597971e79c30ec9caa32047b4d02e7c821079928e6ad64c04768b),(64,0x2536cd09ec0364c923097d63d29732c49e11b0b288690034b3f0306a90077db0119306b704d83765c0656956e20336bc8138c805475a01b6d26a265c10d8a380b7fea30716b0c71d05b6b70416b300b65c067c0eb6c9616c9da605003cc78038),(64,0x71d0496b70416b300b65c067c0eb6c9616c9da605002ac780267a008b95b7867602866ad8ee00c79e14c89500a6c32dd19d059e2f2fde03b40a7873da3b8d8b1167f22575522168e00219a8101a29c019a93b0020f49ca0fcd730f4bf726772e),(64,0xc6d0f6842062697cf56afb1167f22568e180da219a8101a29c019a93b0020f49ca0fcd730f4bf726772e2538bc64702b78bcdf1c394e00a0206de7db03f6b704d83765c0656956e2b6c6bcd3200a050b390196a265c10d8a380b7fea30716b0c),(64,0x6c23010086af2fd0599ceac167f21968e17480d64c0c3e3a8a2657013643b080068c804000a24298c662117c85063962b0882b0386de64112101a05000605a6576f764703966e646044004116ca46dd6c23010086af2fd059d828fca7873d070),
 (64,0x23e69660d19a76f71124196a6470b9d63d29b08a8e03c121059ac167f2197552157557500c3e3a8a2657013643b080068c804000a24298c66213565c063962b08e0da6a0386de64112101a05000605a6576f764703966e646044004116ca46dd),(60,0xa4400c0789047d1246db212e7568d800a18c79f00e8d92368f901223e7450116bc65e07768b7910e9844d41bbe0440042706ae1dede86b001801a078cf11fc79901881c65a8330bd7d70000db67c73282b034e3ee2dad95ed010)
]
private lemma gY : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 17 28 (((qg 0 6 16 zR&&&rev3)>>>7)>>>21)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 16 rev2 ci0) ⟨[],0,0,d_gY⟩).1=true:=by decide +kernel
private lemma bg : ∀ x ∈ List.range' 331 1,q0Ok zg zR qm yQ yP x:=
  q0Ok_single rfl rfl rfl (allOk_zP3 rfl rfl rfl rfl rfl rfl (allOk_of_qH gR) (allOk_of_qH gW) (allOk_of_qH gY))
private lemma bn : (qH (List.range' 332 6) (q0 zg zR qm yQ yP) ⟨[],0,0,[]⟩).1=true:=by decide +kernel
private def d_gb : List (Nat × Nat):=[
 (64,0x118b9700427a68a3a999f98165e66200365197803b67803b7d89137ead0301c99f00869000206012171d0858a279a111b748e428a70002225e6940858712167e51f670d2436cd2577ec26e77017f91e26c7a722a77a1ff881228d206ef4c9827),(64,0x858a2000127b746f40280062b6bd62ac64600700802698165e66200365105b67803b8e6654041786669d0301c82b002064016daa030272b15004ced2bc6b602029264627a8f91e076f0162727450441cc074dc02107a200629800801028c008),(64,0x4d6f96a30068126bc69804002c6f32fd71d0df6ed65c06564705199f90169003401674142127e77018f91e27c7a7008d2b20fa716d76cb1751f089d46121c8c673d2410046af3a97850481126e302a876934e290ca00012804e6c0018bf871c),(64,0x27077018191ed69a83201881e3b1752128c6d821868307110126bd0106bd0166a701484e71c0df6ed65c04d80b04db510406ae02206606206c0a600008202403226669f00a08a06206c0a600008202002c6cb22102e26068575a0d76d106d65c),(64,0x9a10202367f221679d1eb88e214e0a90f82765e065cb404db51040a3f17791e6d30b9c77881734175b2b006c156be06fcb404db5104027077018191ed69a83201881e3b1752128c67850481126e302a876934b2b006c156be06fcb404db51040),(64,0xa3c5a68700602c00697c89e00805a0040ca0a4641d4c77197c020262ac201826298c0321f8aff22a70f00e27a698a111b676f6de65e1298a279a08dc5a6870060302806b69a765e061ba60000a5657872047b9f03c12101681b129000129),
 (64,0x1c076f6de64c00b75a02bb71724bdebb205f6dbb9201b6f40541216ac12e062af1b6b0242846b602084312e12cd542407f20d2b4f220b12200c8a06d7b71fea66d96827e29e391ff8811180e0a7101c7387dc1eb91113211689300d65e1298a2),(64,0xd682398d0ac3ac42168c6846922e2964c25969e6d700c12e0628b7b6b6582a0646009b0164c01165e66287203d64c057e21099930669c5a646da605400e2a0b05274ac201a2707e92287992266e601027498c03c1f8aff23470f00628c6aecea),(64,0xb6b0200062a864601b64c00b75a0136a2b71e210a96db669c58a940500042a8a5d8a804a24298c03e1feaff23c70f0408152940081c876f6ac13c062af1b6b0242926b60286f300613c12cd54022c780e0b4f0246af29901cacd07b7b71f89b4),(64,0x461feaff24470f048815ceb1d076f6ac144062af1b6b02429a6b60306f300614412cd5402ac780e8b4f02c6af299024acd0837b72009b40049372416cd2418b486dcd690f2168c6846922921a7800a6bda3b8d864c26769e6d700c13c0628b7),(64,0x6ec2098811220e0a7101c95d7dc1f591113cd520186b90166b964c26f69e6d700c1440628b7b6b0200062b069fa3000201165e75700d00202568b0027fe03fb7864e0020a57d002f669647023004c4a6400060600042b000805a8a805224298c),(64,0xa118890042127f587628ac9229001401228a0085ed01c264ac201826895c2926b628e6ad00c25c69660d1b476f21a70f64769b7011b7647057b6d83767902c121c475858ac0042686982486a075d03021275f7820558ee827921a7800a6bd95d),
 (64,0x647b6773079a7011b973364796cb58be99047d1264db20241f8aff00a27c6ae2508f900e25c74570169b7011b9657053b6d902679034012096bf40056696d5662701cdb16564775706599f69d7c32867121b0af189e6d81b0d92012212799018),(64,0x9130b365ccb204471d0357ce05165ca0704ccb7cd3bc4b4000607ecad7687b6d9566202968b95a9846a26f9b1e03cdebc3bcb7cd300e7b6ad62358b41cc7a280cd97e2964c2417971cf9c31cb77fa1964c24772e2336cd07eb9480a0310001f5),(64,0x7c1d201001803c7211fd0447c81c679f03272122103279e26401275f29a6b60248ad1f8de86b00180227035ed01208e1e46492087992866ad01881c0db0001097b9971028cb74251f689d41d2228c6a3b60d19676f9fdd828fca3ab8bd95dd0),(64,0x13464106a02006672169812c06206cc820580100282dc72bb62bcb0f213464101c01668301e0382da7a70647211b90102bc69faf730106e6af2fd00a19811c00c0507211dd05e6afb0c08019403868376804612e13401034103e2706ae03a002),(64,0x1097b9971dbc8a800e7b6ad62358b442580cd82db8a908626af6541feaff00e97d2328f90126b90186bd0166bd07e16609400c01a6a7b117971e99c31fd77e6cc7e22b26460259098c3bb21176e879a031a960380706af0122bc6ae00a0540ca),(64,0x66c962732d3200e0441218ee8fca3ab8bd95dd09130b365ccb204471d035a2064e6b70637d09287326bc72bdb004ccb78b6035b4c916bc4b4064c2477971d59c31e977e797a32035b4d01c7c81fe79927c6ad64c03568bb1ccb2b537570c7000),
 (64,0x176be7660247cfae3b4450046a74419ce64c23d7972416cc67a1df77ea1964c24372e22f6cd07ac0300c07c9047d124a98c01365e063bb2105a2f0376696f46d407cbf41f8799a39d689779491097b997102800824aac220070f64702d73ec28),(42,0x64004170be794b84e6620e3930e1a04b643be2e0d00669803c27065169b0e3be0962bbcaa2bf56f70e3be0962bbcaa2d2c22b68e002836079016987d69068)
]
private lemma gb : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 15 7 (((qg 0 6 23 zR&&&rev3)>>>7)>>>0)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 23 rev2 ci0) ⟨[],0,0,d_gb⟩).1=true:=by decide +kernel
private def d_gc : List (Nat × Nat):=[
 (64,0xd205804892d6e30327bcc376af010d3f6bd0146af94ad267dc1f988e0d09676ba7a36b20c3bebbe3a960340247bd15075628870001e7a01370001299a18766c32210088ad1f97086d77032b92e182131d21a8c69fd0d205804892d6e30327bc),(64,0x12cd5423a7f20ccb4f21ab121e270d22f6cd2437ecadd82700e6af7118a77dc1f388e0ca96794b6d00fc65fd4c028690066df365f0829900e50000fd69c065a7dd6b0e50000fd69c065a7daa10e4896c0a46900c6f34652e173d31d0046a74ed),(64,0x20ed5925369e6d700c1280628b7b6b7ae02adfb68928864600764600f64c97702daacb547200b100e01ea2f02589c65100605004065902014675629e70022c68400a26e7d322a773121004ce91b476f6ac128062af1b6b02427e6b601a843128),(64,0x8330296696ed0001a36477eb02804426868564c0536ed00014b733b6d9026790300506b958502a88b0487f104084e7fe08b7b721c9b402879e1fa7f6034c8102281c08b7b702a8a90227b62496cd2498b40598ee2e11d07a289aa09a4d0d6b2f),(64,0x49b4c02a8a900c9372496888627215415692e1c455a521e8c61d07a2a8f8cc006082cad94d6b995d7dc1f588e0cc9676dd0e69ca1e19c30e6bf725972e2456cd090c0300203acff644042ac603acff6440136de6781e1647055c5ab8e02c6b3),(64,0x1806c7f100c2b200801a0c0c0304c7215a901206605814c0746b06dd2b20085cd2b295e0407031fd64c872049b7167c6630000c19df95200272b64065100605400a26401275f2a46b604084e7fe049b4c21c9b402879e1fa7f629079c02281c),
 (64,0xaf70826a90376b387204965c10dd106f99da9616c9da6aa202801001c030016058094c9103601a0346980201da0c07940180302ae0081990806520752d477002bcdf04965c1a3c586bcb8e0302d27a764ca3227564796c0300060121e607601a),(64,0x2228c61d47a2e389fd8fe8cc006082cad94d6b90146bd0126bd0186b9bcab117dc1fd88e0d4cfd64c25d72e2498bcb0478bc851038a389c6de00e02800606e0586420a868167a89e0300427030280501b46da0420166dc0242b400402229477c),(64,0x527c81d479f04072122175a061b7167c6630000c19df95200272b64065100605401425e01275f2a86b6044acd061b4c2209b401c2786462616cd2618b401e8ad1f47f628a79c01826869404383104b6bc80983f0400248a9569845000cd62e1),(64,0x7c90e30000fd69c065a7daa10e2896b9d4690106a74652e1a8fc377f80dc7c194d6a7006086cad01c0126b90186bd0166bdb117dc1fd88e0d4cfd0206b901e6b964c26172e24d6cd2496cd655043d10d18bebbe3a960340587bd1847562bc700),(64,0x60d1b076f64769b7011b7647057b6d83767902c121c475858ac0042686982486a075d03021275f7820558ee8278ccac17dc1f188e0c896794b06a0760fc65fd4c0286900287a50600f466a0070606970386b302f6b70fd66b00265505da7d03c),(64,0xe096bf47500116d5662701cdb16564700d73e6db99f69d75e2827121acaf189e6d81acd920120a41ca6c8008102db965400222c04277c01c014286c9228c01469900215a0600b277c0205ed29670001426895c28e6b600c260c7d00825c696),
 (64,0x7f18ee82146121a8c6b9560d82ea09a4d64c2417971cf77fa1906416477fb0364c24772e2336cd0861ba6b080a0310001f5647b6773079a7011b973364796cb5800c01edfb7d127c6ae24c8f900a25c7457fe69b7011b9657053b6d902679034),(64,0x75706599f69daa12927121b4af189e6d81b4d9201621279903e6f369f66e2127f50206c966e0261ea7f50240026c900629067a0101061666dc0185ed29e7000306c32212966b61c076f28e6ad28a00458502681527a80465275d04221275f01c),(64,0x77fb0364c25972e2456cd090b9480a0430001f5647b6773079a02d0001b973364796c28c00465e69b02d0001b9657053b6d9026790340220861e400ca6f65a66202d78b00016564775706599f69daa12740186496bed3966202d78b000165647),(64,0xb198d3b1e924ac3ac4a8f89b84ec63ba98cb99905475add0b8a0a1b92b9b05471d035996840047b92999058c9000e81c077c1b00e7b6ad62358b4d8300ca907d16af00c1c800c06288d00a6b9010d3f6bd0146a794a95d7971e177fa19076164),(64,0xad6d04ba904bc23058d00b8a09d9bab9b058d05996840043c2305ce3000881c02f83104b6bc80983f040c80a8fcc6acb71c039ba98cb99905475a0136a2b8a0a1b92b9b054902663996840047b929990582806b601281c039b4ca39d68033),(64,0x687b0c27e6b60080e018a64965a0d3c3827470042582131d21a8c619276f846c3d8ccada251664649ad6d04ba904bc23058d00b8a09d9bab9b058d05996840043c2305ce3000881c02f83104b6bc80983f040c80a8f8ccada033b198d3b1e030),
 (64,0x527032fd04e2686982b069824c852aa00296de65e23574f013e1199f69f0340446c319900a17c11c00c03c6c31dd29eb621041746b429c9b302a2686ae022bf06cf0286c31fd0287c81aa79f01e6c322101a6c271d0d367065c035c9780b7a3),(64,0x95d7971e19c31f577e6cc7e229664602f6de65e69b0d70000a9ab19309db7938139a00409500400c200412e64106a0240548ad0250000a90001db6cc6dd0076476f70c500097912d6470539746900347240000a90001db7129a06dd2c0008301),(64,0x2a49b303279e202de86b00180306c35ed01c08e1e48612087992906ad0266f371d0db8a37cf08fc97647ce5694c6501870322101881c0dbc38e3e4251f689d41dc4531d21e8c6a3a60d9fdc3d00cd21e2cdfce13010d3f6bd0d412007c00c94a),(64,0x1db7129a06dd2e20083010707212fd01c2bc6982d269826e8521b9c547e365e24766c793a0c00c02c0627031990707f106c65207503017011c6792bc00820104e7031fd0042ae7ef26e01275f2b26b61dc76f2a66c00260801020ca68301c),(64,0xbfea5466c70b033bbe05006e6a90176d27869e86b2bfea5466c70b033bbe0500042c8e1482002300e6461e5930c5a66c765009002004651040b0178100a1080040cac8206a03007272103e22e07cb5b01a78100a1080d0c8206a02c6630000b1),(64,0x8626af0101c800c06288d00e6b90146bd0126bd0d812007c00cbca07e16609400c01a6a7b117971e99c31fd77ea1965e9780297860007200c390993073e9a06d500a0380548431300580ac02a67acf802805070303628a6460136d27869e86b2),
 (64,0x83520007601ab5c2a46462798bc050c7f04c7f10486b958504465207502a8ad2007f60287035ed0242686ae20479928c6ad0226f371d0d78a37cf08fc97647ce569400a9a572122101481c0d7c382787004252228c61d47a2e389fda9cdb8a90),(64,0x1026e304277c0240126b90186bd0166bdd267971e59c31f977ea1965e0156a3a20be2837a5cc0e6e2033bbe0580466a90176b304da20be283765c0637d06e2b6c6bcd3200a05404a7b60116696a3a20be2837a5cc0e6e2033bbe0580082a06ae),(64,0x39a2064e79684f0637d08d16bce1200a05875a0136a2a206780610000b57d0a956bc72bdb0054902663a2064e79684005b7d08d16bce1200a05c2806b601281c039b4ca39d68033b198d3b1e924ac3ac4a8fc377f80dc7c194d6a700a082058),(64,0x25867200a02a0d01786cf0262586721fd0306a91ac79f01c25895c00e8366476f70cb67065c035c9780b7a3687b0c2806b600a0e0a586447570cbc382767001a07516fc00a060166a170181210046ee245cfa1f86844216ef441827cc6acb71c),(64,0x69400a7726c322101081c0d3c3827470042582131d21a8c69fda09a4d07cc6500e0f2c3e0506c00286c1664dfb7d17030062a26856697b900b6470b700010f84586d0350068139a003c00a16ed5203a25468a3212a0b621061746b429e9b3028),(64,0x70042582131d21a8c69fda9cdb8a908626af010d3f6bd0146af94a95d7972576cc67a1f577e6cc6d728c69800a0fc04c0b8000c3e03aa1302c00011817600c02470332128a651dec1020ca68301c2889b301e6f371d0d38a37cf08fc97647ce5),
 (64,0x71702028e65101965e7571cf845647971b5d2887ef15011e8937a365e7571f36479719249280026be0eb0001677129a002400229000832502270332128ca652889b301e6f371d0d38a37cf08fc97647ce569400a7726c322101081c0d3c38274),(64,0x17db727e89d29a0028002a1132501c6c232102298727a9b32767a7070176be766024fcfaad544500c6a74416d331d82e8fec376af010d3f6bd0146af94a95d7972576cc67a1f577e6cc6d70a205804c0a002a67a03aa1302c28a6c00981726da),(64,0x170be794d84e6620cd6e8930e1a04b643be2b9f03c2789500e689627c6516f70ebbe0962bbc03c0082766467fe0eb0000ffbe3a7da51d2e01766365c16fa6c0438bb0386b3655137c85061d3466382b9a527e64624368e00e8b907979466365c),(10,0x8860246421026e306202073d06c004)
]
private lemma gc : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 1 22 (((qg 0 6 23 zR&&&rev3)>>>7)>>>15)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 23 rev2 ci0) ⟨[],0,0,d_gc⟩).1=true:=by decide +kernel
private lemma gX : (qH (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;let rev3:=qJ 6 38 7 (rev2>>>7) qm;zP 22 23 (((qg 0 6 23 zR&&&rev3)>>>7)>>>16)) (let ci0:=qg 0 6 7 qm;let rev2:=qJ 6 38 7 (ci0>>>7) qm;zh zg zR yQ yP 7 23 rev2 ci0) ⟨[],0,0,[]⟩).1=true:=by decide +kernel
private lemma s4_w_8 : ∀ x ∈ List.range' 338 1,q0Ok zg zR qm yQ yP x:=
  q0Ok_single rfl rfl rfl (allOk_zP3 rfl rfl rfl rfl rfl rfl (allOk_of_qH gb) (allOk_of_qH gc) (allOk_of_qH gX))
private def d_bx : List (Nat × Nat):=[
 (64,0x7902067e51e670d2336cd2477ec8ee66d4c9b2b006c156be06fcb404db5104027077018191ed69a832018592019aec74212bf17850481126e302a876934b2b006c156be06fcb404db5104027077018191ed69a832018592019aec74212bf1d82),(64,0xb746f402800629c64602d66c65e079b7f743657e22771ceb02625ab1501e25a7450381c8074dc02007a200e280698bcf108b97a5465e0cf65e12565704b6bc72bdb003028670000426268a3a99a765e0257d7b7f78b78ba4203412101681b75d),(64,0x9b4a832318d06f35416c15a5c3965e02d65c097d8d87c01bd64722acd06f7b71ec9b40067b622d6cd22d8b4c390c600012804e6c08ca64c2417972456cc67a1e377ea1964c24772e2338bce1c07b0001bb81283700e01c66c65e75d063000127),(64,0x7b6d9566202968b95a9846a26f9b1e03cdebc3bcb7cd300e7b6ad62358b41cc7a280cc39b950067b66be03165c097ded87c01bd64772acd0737b71f09b4a832316cd2318b46b3cd6c39b956a565e03165c097ded87c01bd64772acd0737b71f0),(64,0xac17971dd9c30e29caa3203db4d0247c82067992846ad64c03d68bb1ccb2b537570cf0001097b997102801e8a80167b6e3223d8b442590f80cc398fca3ab8bd95dd09130b365ccb204471d0357ce05165ca0704ccb7cd3bc4b4000607ecad768),(64,0xa3203bb19aaf64ca320156a265c0b365ccb2044647a3203b6b765505165ca0704c0308a80222606856d103bb19a992826ad64c03bdee6eda5c66c96299303c0062706ae7034218ee1ee89d41d90fb40ac16ec205859219966002140c73c73895),
 (64,0x6d00fc65fd4c0287816d00fc65fd4c7ee0e4896c0a46900c6f34652e173d31d0046a74ed0d205804892d6e30327bc8fcac16ec205859219966002140c73c738950146a70126a70060e28960040ea1646c80040e2bf725972e2456cd090b9480a),(64,0x2986b6290a130de1826c001428e9b3026ce70de1826c0014284700082ccb212bf30d4b4f222b12000221966232abb1e270d22f6cd2437ecadd82700e6af7118a77dc1f388e0ca9676ba6550e50000fd69c065a7d030690066df365f08202400a),(64,0x89aa09a4d0d6b2f20ed592576f6b1169e018e096cc6d7dc90bc07804208adc901a02800c042dfb7d12a06aeda81d476f6de64c66200b64c75700d67c68b73364764d0c1724a549db64600394e0541216f9a547cf17165e0a1b0499f649006034),(64,0x2318d06f35416c15a58fe8cc006082cad94d6b995d7dc1f588e0cc9676dd0e69ca1e19c30e6bf725972e2456cd090b9480a6f718b78b64705365701fb8e03002479e1f67f6030c8101e81c0877b70268a901e7b62456cd2458b48ee2e11d07a2),(64,0x25201275f2966b666c65e75702965c0f90000919a765701b64ac4bd9c1be85801e703b7601679e1e87f627e79c01081c03783104b6bc80983f0400188a956921ebf11d07a2a8fb956a565e03165c097ded87c01bd64772acd031b4c1f09b4a83),(64,0x6b601681c07f871e2e0167b6e3223d8b48eed838cc006082cad94d6b90146bd0126bd64c25572e2416cd23d8bc016036cff6cf03e8396cf036cff6446be65565a04bb1904f64eb920176d1013e250506d101565e75702965c18b952a4003c00e),
 (64,0x6bcb8e04c2806b601281c039b4ca39d68033b198d3b1e924ac3ac4a8f8ccc7b7971d977fa1906e16477fb038a772ee32088b9467a71c03dba98cb99905464864a678025b8a0a1b92b9b0546476f703375304167806764ec0e7a36bcb8e04c284),(64,0x8d3b1e030000ad6d04ba904bc23058d00b8a09d9bab9b058d0575304167806764ec0e7a36bcb8e04ce3000881c02f83104b6bc80983f040c80a8fcc6acb71c039ba98cb99905475a0136a2b8a0a1b92b9b05490266375304167806764ec0e7a3),(64,0x3a78a1fd2ac7a70368ad20c7f6046c810306c30122087992986ad02e7c8c860db8a37cf08fc97647ce5694c6501878a22171d18f7436577a3e1166e0020382866b601881c0dbc38e3e4250186bd1b9c4531d1d47a2e389fda9c8ccada033b19),(64,0x3864204c0b401667a0320066510110442beb6269f01400801203a05803a92a04c0b401265f8200329a40540042bc64604565e8201cf7b99717ee2c064603f65e8202457e89d29a00240022c000830104e7213212bc9b302029269f2b0008201),(64,0x4277c0240126b90d812007c00cbca0d6c6d0b484204e68302801a6bdb117971e99c31fd77e79771c0db6b208fc9780b7a3687b0b0280142626922ae004a6f01565e6f703ba20be26b30a9c0e0177e364882b05803c78a02229200873601477c),(64,0x24a2064ecdc0b56439d200c95264aa1200a0547ff00803a05864204001606601601264100601200201a04828c6b601e81c045b4c2826ad01079e03fb198d3b1e03000eac30188a027095e569ac4a8fc377f80dc7c194d6a700a0820581026e3),
 (64,0x382866b601881c0dbc38e3e4250186bd1b9c4531d1d47a2e389fda9ccc68d88a772e037b198d3b1e030c55b198d3b1e034b089e8e3a8a270bb6cc49e11b0c27269001eb3f01a6a971c045a2064e79684f0637d08d16bce1200a05875a01b002),(64,0x132d0c03403001a14011e683da02c000832504e7213212bc9b302029269f2b000820103a78a1fd2ac7a70368ad20c7f6046c810306c30122087992986ad02e7c8c860db8a37cf08fc97647ce5694c6501878a22171d18f7436577a3e1166e002),(64,0x280142626922ae690cf900801203a05803a92a74d0a801265f01703277c05003c78a02229200873601477c03864204c0b401667a0320066510110442be65100a69f01e012008030094132d0ca0d2bc00802e16075600e69f01e012008030094),(64,0x66025fcfa00288b44501c6a74410186bd1b9c4531d1d47a2e389fd8fec377f80dc7c194d6a700a0820581026e304277c0240126b90186afbca0d6c6d0b484204e68302801a6bdb1179725f6cc67a1fd77e79771c0db6b208fc9780b7a3687b0b),(64,0x100f61860104a92bc79c04278a2211e276f00e0260d0132d0c7ae2a4008016292008201cdf04965c105ab871699f69fcf52920081e179a04965c17db727e89d29a002800297c32502472132101c78a1dd28e9b301478a1fd2867a7080176be7),(64,0x5a65200edaa0586f30126cf01003a0587a574d05804e01066a0170329a405005026c6ae2287f605879e00964100c6cf01003a0587a574d05805664601a0386410050100580602646ae008256aff0142b4c9207e64b0d20282c86b62c470002e),
 (64,0x643be2b9f03c2886516626620d1c850a5643be2a9603c01678a0160f68962900046780ddc850a5643be2a9665d28a6467010fb0000ffbe3a7da5128e64670104965c16fa6c0438bb0386900f80860aad0cbcb6cf0100d00c806865f058010030),(49,0xc377f80dc7c194d6a700a0820581026e304277c02401223a01e6640286421026e30620202726510dd6b20b564364c04b97469003001a6bd07c004170be701c01e84e6626620d16e8be0)
]
private lemma bx : (qH (List.range' 339 10) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bx⟩).1=true:=by decide +kernel
private def d_bC : List (Nat × Nat):=[
 (64,0x966ac17dc1f19111408950020e29ca0ead730e2bf725572e2416cd08cb9480ac401f969ce2202864c97702d0001f1cac028002662662bc5159dee765765c586de01097b0347c9c401f969ce227ee036cff73678a09d0189878ee90f6c15a5922),(64,0x8cb9480ac401f969ce2202864c0116a26d184f15d6d103969c01b64c00767904000266266202b00264d64d64d0a967802976576569501b6de01097b0447c9c401f969ce227ee036cff73678a09d0189878ee90faefb956a5ac16ec253a73219),(64,0x3969c01b64c00767904000266266202b00264d64d64d0a967802976576569501b6de01097b0447c9c401f969ce227ee036cff73678a09d0189878ee90fb40ac16ec253a73219966002140c73c738950020e29ca0ead730e2bf725572e2416cd),(64,0x2c002a1109d02698727e95e27a9b32767a71240f284204c6602577a4ad51bda781b9b148468fe8fcac16ec253a73219966002140c73c738950020e29ca0ead730e2bf725572e2416cd08cb9480ac401f969ce2202864c0116a26d184f15d6d1),(64,0xa2f0399a102c014d2e69b6559791f969ce2202c0148b90120062400406cf28277c05a21a75f01229269f00a05a7a505810206a016cf405a21a75f58900c28e804146d5200ab5e301012a1107902c6c25a90326af3217946637530a9678053a10),(64,0x28a8715a41a41a41a41a41a41a41921a3a73d120a6284204c94dd3f19a93bc4700e00a1440c603ca1301c27c6516f7c4016700007b643732a4003028000467819f00007b6e502800c2766460176637530a967802969c0236c50408458f31e5),
 (64,0xb5b1ba6bb0600187aeb5b0c80f00106d76f50286ac0080781520080609822027e56d3006008b3f6a55c916ebac65b97702ba5b86d0377910bb834047b9f0308ba07c1c40166890cedb969807c1c872300812811c0127360820f60e40106a5221),(64,0x6dbd6640141d868652178121e0027ad01c01c8ba9cd0046a78a767f8f217680da0c64abb216d647c40029a0c7da75e97d2308f901001a21e75f00a1d67f601025e69465506b95ba2164e8ae02c0128a926a79c00a83b0591de6e671573888a),(64,0x100801e464965a65507395ba2164e8ae02ca39016c8101283b05973d4611fa70f20e04e9ed7157e064c23f6647d100c0621786bb04277c76600c0620c80ae0106d702a9a402c6ac062078110d0777c02421a7786d30060621d86dc0146a5485),(64,0xd3fa906bb6af07416209400c71164c25967f22368e17e80d64c01579169b15d657035000029a0c7daafe97d2388f901801ac5964401165e655073bebd186d274f015809006a3804002878d224ad402e8a80226ee69f2227f0b5c010024024a2c),(64,0xe1505fbb204f9ea66cc5a6db793a380400088d92308f900c01e21e75f00a1d67f6010078cf11f279901026269465a69b94912f6639dae0da6a030012246ac226e6ad00a23eb1587d0dd1fa70fdf4059bc6160062b5b01801c9d1186096cf86ca),(64,0xac504c0180dedb900e1ea7f6014272c922428de0128364a928270027ec5125695c00a6cb0dd00624e68c4c921e04e9ed8670fd73d75d190858783b767e0a4464c05f79104f6e879104766c96264cb67648793a380507b200a07890468924668a),
 (64,0x84700a0de17601268925601266402a91200824e68c68900411005a0066bf6a002202c00c6cb6790026900d003e05a00601a0740400127c374165422c0140149a401c01402ac5964475069b65a00364875a0c78a3a5b86d07576573e64869900b),(64,0x6480019777c46596542200140149a486301ac596bb651220014b5c82301426269466206f95b6638098ae0300126714a927279c012a2c00e83b059b264c920e04e9ed715c24191a9700a116c9101c88f71100869011005a00601ac416a0022030),(64,0x8de28270001224ec7d00e24ab1500a25695cc000dd21e04e9ed8670fd73d75d190858783b7678121e0027ad01c01c8bad21012689d3f9cd0086a764ce2621f68e17a80da6f00dbb216d647061a0c7dabd36a96be65a00dbb2129b72647061a0c),(64,0x69011005a00601ac416a002203084700a0de17601268925667200c69011005a0066bf6a0022a516cb8896900d003e05a00601a0740400127c27416542280140149a48dc02ac596bb651228014b5c823014084cf10981ca6c80180dedb9d5323e),(64,0x6af38571564c23f66469a06207610001064600c03277c02c6d30060621d86dc0146a5485006dbd6640141d86865210beb8104a00c00c01401c8d60c7c13038bf80cbc13a0d9c70067f1be6715a4400611007ec41722768116c9101c88f711008),(64,0x6d38a76ec2078811200e0a7101c65e655063bb211766c74f047b5172297d2348f901401a21e75f00a02e2206e1018074cf11f67990188d921000004c683c551301306790026c920602e88fb58221016659365916012c8100e83b19d6a51d9002),
 (64,0xa716ba65502965c0ffe109780470026956bc6980386486480c601a05000609c6576f764704d73b00369804800008203e13e81401294b67144519db264410026af38571500206568f733794bebd29648657043793a380448baa906896af00a6bd),(64,0xe1200cb0065968921e02a9a47e202a21e00c6cfd531ee04688f27a79c0166594a90168a800421e9640dd8d82212e16a51d90026a74c97156541220fa67b0188baa906896af00402c74d03c11468300003401a6c07c26a78a76ec2078811200e0),(64,0x85822865db765696541220fa67b0188ba9cd0046a700a6bd6d37e47dc1ef88e0c6cfd65e00764abb216d74f059a0c97b64a00803c00813013086121e96401497d0de0640ce008032a136eb0cea586440116de64a67803f65e75d0f7647061648),(64,0x486bf052766bf500d6bc75a12b68b6d1091b6d669961c4b03c008088cf11fa79900c0e2a58862216ad401013c11c01286200822802a9a401801402e21e75fd5323e8de01224eb1527e00422100a256ac2006252c7dc0a0dd8f00fd8d875d194),(64,0xa380408ba07c1c40166890cedb969807c1c872300812811c0127360820f60e40106a52210028a871564c23f72e22b6887d1e28014953ac6028ac6028ac6655195a9700a11ac9101c88f82169811a0180480906b00000340288ac72b00411a018),(64,0x1f0074dc004465948900e28c646234ad400c28c008345008bcf01027e712bcf2010308a82880042210206715cd0001ae8580146c4199008d2b03c21275f0167f15698d807573d1d9006c810028a971500206581879473e794bebd2964c047793),
 (64,0x6510d37cf03f6a28c29d86d103382b03c82195d72e23f6cd23b6887d112e07ec4172276801200e1100180486bf01c01401e02c02278d71c023c76727c6a648b610010116c60221341306640221cade800467b0320cedb90261f07f60468d701c),(29,0x8872c04e098c3f0540148290d600811200004e6c06d8074a7200607800acdd93f64501a21e75f00e6bd268)
]
private lemma bC : (qH (List.range' 349 309) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bC⟩).1=true:=by decide +kernel
private def d_bM : List (Nat × Nat):=[
 (64,0x6b3245a106600116d52036a3dc479a1830000cd8db6dc01a13ad5201814289501813a11689300dd3824364ec8e7ae04403e0621140147810647581041646c802a6a74212e105901ec81a3901265936594a22100e83b19d214bf10026af385715),(64,0x188baa906896af1200e2852b2b8a76ec20785921b96600811e060080aa88e065884300c12a06408ca5697f13013064900766a00b12a654039dee00a640024001011792772ce701007a0641100506c07af074a720162348f902001ac59644017),(64,0x7341b900275710b64e00292304f64704166c74f65a01b78903c9d16bd0046bd64c24772e233db6e28014dd7ac6030ac603021275f0060dc03e07e0740420106d80dc03e06209001478103475819c858e18b76569210bf17151187f00ca052010),(64,0x69a00600807c1ca0107d32666ae23ea1c6bb74169823c69701ab5c0941c067500a1fe79901c6716980941ca950c5526ac922740140166cb20101a6713450060941c06754890067415cd00a6c40bd00e23eb158d822187d0dd002246ac2ca90fd),(64,0xcfc1365d8d9032b2a78d237db6c7f00a7f11cc9a2585be665b6fc085a5b6b20a5a5565e04b9746900307fb00a12811e0106897bf00a0801c40166890d2a586bb00607e03600412e008b6a024bfbb5b07c1dc6921281306642308f901001ec59),(64,0x287f000a8e002c665b3d020bf8c400a790971f6f9647bbb7c27b612983a0088d9032b2a78d237db6c7f00a7f11cc9a2585be671508872c04e098c3f0540148299ea670941a50640a6a038bf8c400937cf0658c29d864e647a30716b0b0087b6),
 (64,0x5ed22c85624077325474426898a27c6450fd00a01c26e664284e1487225f00e01054165e02900016b6470c96bc00101100c7ae94c208e0c02edbd66401420068652122867d004272698220a2100c2b90d0b4f21eb128ee90f8740e274d03c066),(64,0x4b6b30157cf1db73364889cb6100c03007083603cc4d2dd0302aa64625c79902e2aa0084a902a2a664626aad4028c4d3650242a264606820e0386cf022da922101e29e64628601275f01c29e0080dd0042ae6460239e06d523d7056dd2ae008),(64,0x25480823e79925277326279d24cad426074427077a25a96426e98a27ece61ca096cf86ca28a6720061740d89e2a1376b28668a00611e7c197f28268c01626aa1c69227e7456be655a320336a26d16550b50001296db0000276486f803c6d1655),(64,0x11b00004764868500caa22d068a01a04e26e6e10082cc7e96550156d10376b302d6d11ef0008ff90169003800606e2666c8080272712dab2dd286a6629ab132c6def014af725e8aa0162c000826e7e5022050af92967f224670d2307f6244856),(64,0xc06cf0029881166836601ed911988116683da00de9ca1d99c30de8968a772ee3200d6d575722fa12687020d2669e01864c2676640100242acbd62c00080162ca71201404001c01607277b0600180282c86456786550439df6d105f78b64c7fe),(64,0x24877325c74427098a2846450fd234da597c2326843fd09accb22abf3252aa328469824a66300c17513c0e004c66f01c248abb258c48836960031184bac8ac0118eeb77a6f24764480a24766669916d0d86f06c91860c001067a1929c0002186),
 (64,0x442aa0081fd044c4d0b902c2b664624c7f602aced5ed0262b264625a7990242b20084a90202ae646268ad401e2ae00836501a2aa6462769640182aa0082210142a66ae286a1c6bb2b66940297276d1235648a10bcbced5ed012c4d0dd234856),(64,0x17f000720057724b6167903006897c04c2b200842100403a03202869900423064a012c3f097000e1d04ec4d0550462a669895300600e7c600a15e0ba01e66c0300462aa6ae06802824672300602c01a0241ac0c00106ba095000e1d04cc4d055),(64,0xa1376b28e68a0061267c197f28a68c016272a1c6922867456be01166c6b3655a320258456d166266204f00010f90c0000276d101fc430506b302d6d1039dd58c30001797249097650050029bf03808494c05e2aa0081996b369b65503b73e000),(64,0xa06402824672300606a26e69207c2727122e80080552b28ed2c6def00cb6025e8aa02c2aa0082b6b7d24e70d2387f624c85625c80824679925a77326a79d254ad426874427877a26296427698a286ce61d2096cf86ca29267200617c0d89e2),(64,0xa1902e2aa7ef2d269801202c02802869900406a0f206a0060568136510130442ba65d00a00a00c05002869907077b06095003400607026e74a097000e1d0022e0d082b88ed2c8c4800c02c02802800a06a0f206a00605672b651013aa22d4672),(64,0xb12252aa394c250d200000290002436f6248abb258c48836960031184bac8ac0118eeb77c7b67f21575521168e00218a81020185918a93b0021341168931ed911134d520020de9ca1d99c30de8968a772ee32088c03e0967f75026d6f664c277),
 (64,0x202cec922aa8de01ea53221016b6036500ec4e4a90069a35ed012af70dd25885626c77328074429498a2a86450fd240686004cee23e686541064dbd664014236686521246da5cec2446843fd0acccb23cbf324c67d00497c24ae0a0f4b4f242),(64,0x389a3565044af70b902c2da6462707f602a9a35ed0262d664627e799024c4e4a90202d264628cad401eb6036501a2ce64629a964018a532210142ca6ae2aaa1c6bb9a36982aa01601a014010c4e69f0042aa01a016c55b608890042aa01ea59),(64,0x602802003a16411668302009894c04ea53199046b603410462ca77c03206625401ccb164600a038054036d9c17600605a64c01903c04c2da6856de73b04200005400023f03202804a9a35c90622ba71231600858978103201008ccff865cee),(64,0xaf70556d10336d10556637cf1db73364889cb6100c0300a297c066b602dd05a9a3585004328a5d9a35a904a9a364676801a8880142520446b003083802c01e0d4b9402007ecec050c4e4210489a35c9048b606460268356c904025e01c683030),(64,0xa1376b2b268a00614a7c197f2ae68c016296a1c6922aa6960063286ae0d616e0000c801e01805c9a30087ad02800683503a0360060068380f005e00006a0260060260029a405c6b304d6d1065cdf0bf0001377249e07650096900340d0836078),(64,0x69f304696565302def024dac29a8aa026dab2aa7e50282e20082ba77802a2d80082ca7f202ca532dab7d27270d25c7f627085628080826a79927e77328e79d278ad428c74429c77a28696429a98a2aace61f6096cf86ca2b66720061a00d89e2),
 (64,0x65d1b930464500e0102fa6e100e30801a66402e2f26b401c31067202c0a024e02072300a01e0a02707230f0c093460080790060be26e74a0e5000e1d01e3240080553068ed00608c28a6c809e97c01030c68a2dd2c8a6600605a2a875f06c2ba),(64,0x9ad9c25d00000a01c2fe6844212f680804a2f66c82f468444130467d0020bc27c6b4302b1301833200831265d1990040e416e0000c801e6ca33c0082c06865a92b868600e00602408a01607277b0600180282b66865852f677a02a2ee6922f4),(64,0x81020185918a93b0021341168931ed911134d520020de9ca1d99c30de8968a772ee32088c03e0967f75026d6f664c27b69e01864c289a1964c29d66401002ea5302c2d800802a2e2008028dab026dac01a33271236200802608c2986e189c01c),(64,0x686004cee23e686541064dbd664014236686521246da5cec2446843fd0acccb23cbf324c67d00497c24ae0a0f4b4f242b12252aa394c250d200000290002436f6248abb258c48836960031184bac8ac0118eeb77c7b67f21575521168e00218a),(64,0x64629a964018a532210142ca6ae2aaa1c6bb9a36982aa01601a014010c4e69f0042aa01a016c55b608890042aa01ea590202cec922aa8de01ea53221016b6036500ec4e4a90069a35ed012af70dd25885626c77328074429498a2a86450fd240),(64,0x5a64c01903c04c2da6856de73b04200005400023f03202804a9a35c90622ba71231600858978103201008ccff865cee0389a3565044af70b902c2da6462707f602a9a35ed0262d664627e799024c4e4a90202d264628cad401eb6036501a2ce),
 (64,0x6b302f6d105ddd58c30001797249097650050029bf0380aa94c060a531996d10156d104d00097917f000720057724b6167903007ccec04ec4e421056af707500431400804eaf70990462ca77c03206625401ccb164600a038054036d9c176006),(64,0x28c74429c77a28696429a98a2aace61f6096cf86ca2b66720061a00d89e2a1376b2b268a00614a7c197f2ae68c016296a1c6922aa6960063146466620c3000111b7f000a1e058af70087ad01283583507400600264604e0b20e602e01401c04c),(64,0x26e74a0d5000e1d01e3140080552f68ed00607c28a6c808e97c0102fc68a2dd2b8a6600604a2a875f05c2ba69f2f46965652f2def014dac28a8aa016dab29a7e50222d80082c27f227270d25c7f627085628080826a79927e77328e79d278ad4),(64,0x1864c289a1964c29d6640100242d8bd6dab0162f671231869800a01409e69907077b0600187ee3180082fc6450992f464500e0102ea6e100e2f801a6640262ea6b401c30067202c09024e02072300a01e0902707230e0c093360080790060ae),(64,0xaa327469823a66300c17512c0e004c66f01c238abb8670046717e7031174bac7b2011059c7b67f21568e170da218a81020185918a93b0021341168931ed911134d520020de9ca1d99c30de8968a772ee32088c03e0967f75026d6f664c27b69e),(64,0x2a664623c7f602ac4d5ed0262a264624a799024da94a902029e646258ad401e29e00836501a29a646266964018da822101497c03601816e0d672301297c0dd22485623877324c74426098a2746450fd224da5cea2226843fd08accb21abf3242),
 (64,0x79a0b76470b5b540276d10459d28126bc69805405497c04001a02026001267a662007e156620116db79479a0b7d1d0000276d10459d28126bc69805009025c69f2ea00807905297c075b6302c00c0b2b94020058cea03cda9421034c4d5c902c),(64,0x85624c80823679924a77325a79d244ad425874426877a25296426698a276ce61c2096cf86ca28267200616c0d89e2a1376b27e68a0061167c197f27a68c016262a1c692276cef02405601e15205206e0220200362a6e14007e156620116db794),(64,0x417868a3b9f0480042d469a6ca05e0181740d0a5964a64c007e1504979479a0b9e210a98a3b9f04408a6710022ea0080792c86450752ac8ed0060422766e1054cea272684421256a6700c2c200824e8aa0182ae00827677823e70d2287f623c),(64,0x5ed01225c0080dd1ea8561fe7732127448c92416650fdc7b67f21575521175575024f67f75025d6f664c267a1901a2ae7ef2c26ae078a4f0c401e01825870d662007e15923a4e0b9e210a98a3a960402ae03868564c007e1504979479a0b9e21),(64,0x79e2107990246c34a90207bd21ead401e6c236501a7c822c9640186f322101425c6ae23ca1c6bb70369823c01601a0140106c369f00423c01a016c556c288900423c01ea5902026069f6c901600225adc66f32210166c236500e6c34a9006703),(64,0x7e0832b3bb3bb3bb3bb3b18609e00e0227d12606989a91a806e00401c6d86f37820dd680006188096cf86ca2486720061320d89e2a1376b24468a0060dc7c197f24068c016228a1c69223c696dbc002226a1c01802c8ad2027f602a7035ed026)
]
private lemma bM : (qH (List.range' 658 45) (q0 zg zR qm yQ yP) ⟨[],0,0,d_bM⟩).1=true:=by decide +kernel
private def d_g0 : List (Nat × Nat):=[
 (64,0x64c02f75309f80b6b102d64700f0019770407e70556d12436f68c91556650fd65e7a365c00b75304580964702dc4a705048680ac167f6622259c102367997f25c698db125c0080556c92466f000225c0080116650750026736b8798a417e0b3b),(64,0xd66680c7b6f600a02e05864209e00067a67a00466867a00e01204879a03f00019500005964796c1fa68672b00a01401601015408802e6e802802225c6ae01a1760d67230048b901626a69f8b90bd00225c97f0dd1f8686585a690046cb8ac075),(64,0x67a67a00466867a00e01204800a1960d6b5b1960d66640161820d66897d20122666ae7410bd0067410dd01401ac0b64204c05068100067a0140240400046c484709964c02b75309f80b6b102d64700f00197704087b0556d52436f67fb155196),(64,0x1f0074dc001488b69f0041f0074008a5901c27469f6c901201625a01801a78a20101288b34500a860489002ce95cd00e250b1500a254c7d006258ac200225c95c8ac0dd1ea8561fe7732127448c92416650fd64c2476f600a02a05864209e000),(64,0x8686e21467d09414209600c200684030b431ec68601c1820100c46cfc091a408c6da01ea590146f30060e805800a0ceaa28230146c20060ec00a11000004e6c08766c301623ca1c6cf7030180161820100a401e6ca2806ae1f07f600c860698),(33,0x65000019300009d6696f00026506737e06506537987e0832b3b18200a0a402401018c01007404e0106801400bedb422865d)
]
private lemma g0 : (qH (List.range' 703 1322) (q0 zg zR qm yQ yP) ⟨[],0,0,d_g0⟩).1=true:=by decide +kernel
theorem uy : vhOk:=
  ⟨gn,
   allOk_of_qH bU,
   allOk_append (allOk_of_qH go) (allOk_append (allOk_of_qH gm) (allOk_append (allOk_of_qH gi) (allOk_append (allOk_of_qH gd) (allOk_append (allOk_of_qH gl) (allOk_of_qH gh))))),
   allOk_of_qH s4_ok4,
   q0Ok_range' rfl rfl (q0Ok_of_qH bo) (q0Ok_range' rfl rfl (q0Ok_of_qH bv) (q0Ok_range' rfl rfl (q0Ok_of_qH bf) (q0Ok_range' rfl rfl (q0Ok_of_qH bP) (q0Ok_range' rfl rfl bw (q0Ok_range' rfl rfl (q0Ok_of_qH bl) (q0Ok_range' rfl rfl bg (q0Ok_range' rfl rfl (q0Ok_of_qH bn) (q0Ok_range' rfl rfl s4_w_8 (q0Ok_range' rfl rfl (q0Ok_of_qH bx) (q0Ok_range' rfl rfl (q0Ok_of_qH bC) (q0Ok_range' rfl rfl (q0Ok_of_qH bM) (q0Ok_of_qH g0))))))))))))⟩
end NS4

open NS1 NS2
private lemma family {n : ℕ} {c : qE} (hcyc : qk n c) {k : ℕ} (hk : 1 ≤ k)
    (hpad : ∀ i < 5, n - 2*qA ((qB n)^[i] c) = k) :
    ∃ (f : Fin 6) (p : Fin 5) (z t : ℕ), 1 ≤ z ∧ n = 9*z+2*t+zs f ∧ c = qW f p z t := by
  -- Adapted from NS6.wf in the same proof.
  obtain ⟨r,hr5,f,p,hz_r,hcr_eq⟩ :=
    NS4.w7
      NS4.uy
      NS3.jA
      hcyc hk hpad
  set cr:=(qB n)^[r] c
  set z:=n - 2*qA cr
  set t:=cr 2 - NS4.qn f p 2
  have hfb_eq : ∀ g q i,NS4.qn g q i=qn g q i:=fun g q i=>rfl
  have hfv_eq : NS4.qW f p z t=qW f p z t:=rfl
  change cr=NS4.qW f p z t at hcr_eq
  rw [hfv_eq] at hcr_eq
  have hv_cr : qO n cr:=hcyc.1 r hr5
  have h2n_cr : 2*qA cr ≤ n:=hv_cr.2.1
  have hsum_fv:=wi f p z t hz_r
  rw [← hcr_eq] at hsum_fv
  have hn_eq : 9*z+2*t+zs f=n:=by
    dsimp [z] at hz_r hsum_fv ⊢
    generalize qA cr=vs at h2n_cr hz_r hsum_fv
    omega
  have hc_back : c=(qB n)^[5 - r] cr:=by
    dsimp [cr]
    rw [← Function.iterate_add_apply,show 5 - r+r=5 by omega,hcyc.2.1]
  have hiter:=wJ f p z t (5 - r) hz_r
  rw [hn_eq,← hcr_eq,← hc_back] at hiter
  set p' : Fin 5:=⟨(p.1+(5 - r)) % 5,Nat.mod_lt _ (by omega)⟩
  exact ⟨f,p',z,t,hz_r,hn_eq.symm,hiter⟩

private lemma crossing : ∀ (f : Fin 6) (q : Fin 5), ∃ i : Fin 5,
    let r : Fin 5 := ⟨(q.val + i.val)%5, Nat.mod_lt _ (by decide)⟩
    qn f r 0 = 0 ∧ qn f r 8 = 1 := by decide +kernel

private lemma marks : ∀ (f : Fin 6) (q : Fin 5), qn f q 0 = 0 → qn f q 8 = 1 →
    qn f q 1 = 1 ∧ qn f q 3 = 1 ∧ qn f q 4 ≤ 1 ∧ qn f q 6 ≤ 1 ∧
    ((qn f q 5 = 2 ∧ qn f q 7 = 0) ∨
      (1 ≤ qn f q 2 ∧ qn f q 5 = 1 ∧ qn f q 7 = 1)) := by decide +kernel

open A164736.CVec

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a164736_R1.H4 := by
  unfold OMA.R_oeis_a164736_R1.H4
  dsimp only
  intro p hp u hu h5 hne hk hall hcases
  obtain ⟨n,c,hc,hd⟩ := translate p hp u hu h5 (fun i hi => (hall i hi).1) hne
  obtain ⟨f,q,z,t,hz,hn,he⟩ := family hc hk (by
    intro i hi
    have h : ((fnNext p)^[i] u) 0 = u 0 := (hall i hi).2.1
    rw [(hd i hi.le).1,h])
  subst n
  subst c
  obtain ⟨i,hi⟩ := crossing f q
  obtain ⟨_,ha,hb,_⟩ := hd i.val (by omega)
  rw [wJ f q z t i.val hz] at ha hb
  have a : ((fnNext p)^[i.val] u) 1 = 0 := ha.symm.trans hi.1
  have b : ((fnNext p)^[i.val] u) 9 = 1 := hb.symm.trans hi.2
  have hu19 : u 1 = 0 ∧ u 9 = 1 := by
    rcases hcases with h | h | h
    · have bad : 1 ≤ ((fnNext p)^[i.val] u) 1 := (h i.val i.isLt).1
      omega
    · have bad : ((fnNext p)^[i.val] u) 9 = 0 := (h i.val i.isLt).2
      omega
    · exact ⟨h.2.1,h.1⟩
  have hpad : 9*z+2*t+zs f - 2*qA (qW f q z t) = 2*u 0 + p := (hd 0 (by decide)).1
  have hw := wi f q z t hz
  have heq : 2*u 0 + p = z := by omega
  have init := (hd 0 (by decide)).2.2.2 rfl
  obtain ⟨h2,h4,h5',h7,h68⟩ := marks f q ((init 0).trans hu19.1) ((init 8).trans hu19.2)
  have e2 : qn f q 1 + (z-1) = u 2 := init 1
  have e3 : qn f q 2 + t = u 3 := init 2
  have e4 : qn f q 3 + (z-1) = u 4 := init 3
  have e5 : qn f q 4 = u 5 := init 4
  have e6 : qn f q 5 + (z-1) = u 6 := init 5
  have e7 : qn f q 6 = u 7 := init 6
  have e8 : qn f q 7 + (z-1) = u 8 := init 7
  rw [heq]
  exact ⟨hu19.1,by omega,by omega,by omega,by omega,hu19.2,by omega⟩
