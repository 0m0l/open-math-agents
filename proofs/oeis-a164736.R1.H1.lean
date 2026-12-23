import OMAReductions.R_oeis_a164736_R1
import Mathlib

-- Credit: @vavo
-- I relate @tarnhold's difference vectors to the nine positive counts in
-- @ApolloLaboratory's proof (#229845). A zero-free vector has no padding,
-- so the checked zero-padding exclusions apply to its five-cycle.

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

private lemma project_ok {v : CVec} {n : ℕ} (hn : 2*v.sum = n) (hv : isValidCVec v) :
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

private lemma project_step {v : CVec} {n : ℕ} (hn : 2*v.sum = n) (hv : isValidCVec v) :
    project (nextCVec 0 v) = qB n (project v) := by
  have hn' : v.sum = n/2 := by omega
  have hb := valOf_valid_bridge hn' hv
  have hh := hb.2.2
  rw [show n%2 = 0 by omega] at hh
  rw [← hh, ← zY (project_ok hn hv), ← value_project v n hn']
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
private lemma translate (u : ℕ → ℕ) (hu : ∀ d ≥ 10, u d = 0)
    (h5 : (fnNext 0)^[5] u = u)
    (hv : ∀ i < 5, fnValid ((fnNext 0)^[i] u))
    (hne : fnNext 0 u ≠ u) :
    ∃ n c, qk n c ∧ n%2 = 0 ∧ ∀ i ≤ 5,
      n - 2*qA ((qB n)^[i] c) = 2*((fnNext 0)^[i] u) 0 := by
  let v : CVec := ⟨u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9⟩
  have h0 : v.get = u := by
    funext d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | d+10 => exact (hu _ (by omega)).symm
  let n := 2*v.sum
  let w := fun i => (nextCVec 0)^[i] v
  have data : ∀ i ≤ 5, (w i).get = (fnNext 0)^[i] u ∧
      2*(w i).sum = n ∧ project (w i) = (qB n)^[i] (project v) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h0,rfl,rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨hg,hs,hp⟩ := ih (by omega)
      have ht := hv i (by omega)
      rw [← hg] at ht
      have ht' : isValidCVec (w i) := ht
      have hw : w (i+1) = nextCVec 0 (w i) := Function.iterate_succ_apply' _ _ _
      rw [hw,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(fnNext_get ht'.1).symm.trans (congrArg (fnNext 0) hg),
        by rw [sum_nextCVec ht'.1,hs], (project_step hs ht').trans (congrArg (qB n) hp)⟩
  refine ⟨n,project v,⟨?_,?_,?_⟩,by dsimp [n]; omega,?_⟩
  · intro i hi
    obtain ⟨hg,hs,hp⟩ := data i (by omega)
    have ht := hv i hi
    rw [← hg] at ht
    rw [← hp]
    exact project_ok hs ht
  · rw [← (data 5 le_rfl).2.2]
    exact congrArg project (get_inj ((data 5 le_rfl).1.trans (h5.trans h0.symm)))
  · intro he
    obtain ⟨hg,hs,hp⟩ := data 1 (by decide)
    have eq : project (w 1) = project v := hp.trans he
    have heq : w 1 = v := project_inj hs eq
    exact hne (hg.symm.trans ((congrArg CVec.get heq).trans h0))
  · intro i hi
    obtain ⟨hg,hs,hp⟩ := data i hi
    rw [← hg,← hp]
    change n - 2*(w i).posSum = 2*(w i).c0
    unfold sum at hs
    unfold posSum
    omega

end CVec
end A164736

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L2092-L5669 (via LTS Wiki)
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
lemma uj {n:Nat}
    (hok : yYOk)
    {c:qE} (hcyc : qk n c)
    (hev : n % 2=0)
    (hz0 : n - 2*qA c=0)
    (hz1 : 0 < n - 2*qA (qB n c)) : False:=by
  obtain ⟨hg0,h1',h2',h3',h4',_⟩:=hok
  simp only [Bool.and_eq_true] at hg0
  set c0:=c;set c1:=qB n c0;set c2:=qB n c1;set c3:=qB n c2;set c4:=qB n c3
  have hc40 : c0=qB n c4:=by
    have:=hcyc.2.1;simpa [Function.iterate_succ_apply',c0,c1,c2,c3,c4] using this.symm
  have hv0 : qO n c0:=hcyc.1 0 (by omega)
  have hv1 : qO n c1:=by simpa [c1] using hcyc.1 1 (by omega)
  have hv2 : qO n c2:=by simpa [Function.iterate_succ_apply',c1,c2] using hcyc.1 2 (by omega)
  have hv3 : qO n c3:=by simpa [Function.iterate_succ_apply',c1,c2,c3] using hcyc.1 3 (by omega)
  have hv4 : qO n c4:=by simpa [Function.iterate_succ_apply',c1,c2,c3,c4] using hcyc.1 4 (by omega)
  set i0:=zK (qf c0) (qV c0);set i1:=zK (qf c1) (qV c1)
  have hi0 : i0 < 45:=(wr (qc hv0).1 (qc hv0).2.1 (qc hv0).2.2.1).1
  have hi1 : i1 < 45:=(wr (qc hv1).1 (qc hv1).2.1 (qc hv1).2.2.1).1
  obtain ⟨_,hs0_eq,_,hm0⟩:=wE hv0 hev
  obtain ⟨_,_,hs1_eq,hm1⟩:=wE hv1 hev
  obtain ⟨hs2_lt,_,_,hm2⟩:=wE hv2 hev
  obtain ⟨hs3_lt,_,_,hm3⟩:=wE hv3 hev
  obtain ⟨hs4_lt,_,_,hm4⟩:=wE hv4 hev
  rw [hs0_eq hz0] at hm0;rw [hs1_eq hz1] at hm1
  set s2:=vJ n c2;set s3:=vJ n c3;set s4:=vJ n c4
  have hadj : ∀ {a b : Nat} {ca cb : qE},a < 90 → b < 90 →
      qZ n (qY zg a) ca → qZ n (qY zg b) cb → cb=qB n ca →
      (qg 0 7 a wk).testBit b=true:=by
    intro a b ca cb ha hb hma hmb hab
    obtain ⟨ra,hra⟩:=h1' a (qt ha)
    unfold yz at hra
    obtain ⟨rb,hrb⟩:=qM hra (qt hb)
    have ht:=yU hrb (jz hma hmb hab) fun q hrc =>
      zL (wq hma hmb hab (by omega) (by omega)) (by intro h;simp at h) hrc
    rwa [zb] at ht
  have e01:=hadj (by omega) (by omega) hm0 hm1 rfl
  have e12:=hadj (by omega) hs2_lt hm1 hm2 rfl
  have e23:=hadj hs2_lt hs3_lt hm2 hm3 rfl
  have e34:=hadj hs3_lt hs4_lt hm3 hm4 rfl
  have e40:=hadj hs4_lt (by omega) hm4 hm0 hc40
  have c40 : (qg 0 7 (2*i0) uC).testBit s4=true:=qu hg0.1.1 hs4_lt (by omega) e40
  have c34 : (qg 0 7 s4 uC).testBit s3=true:=qu hg0.1.1 hs3_lt hs4_lt e34
  have c23 : (qg 0 7 s3 uC).testBit s2=true:=qu hg0.1.1 hs2_lt hs3_lt e23
  set c2i0:=qg 0 7 (2*i0) uC
  set rev2:=qJ 7 90 0 c2i0 uC
  set rev3:=qJ 7 90 0 rev2 uC
  have hr2 : rev2.testBit s3=true:=zO 7 (Nat.zero_le _) (by omega) (by simpa using c40) c34
  have hr3 : rev3.testBit s2=true:=zO 7 (Nat.zero_le _) (by omega) (by simpa using hr2) c23
  have hneo2 : (!qg false 18 ((i0*45+i1)*90+s2) kd)=true:=by
    apply yt hg0.1.2 h2' (by omega)
    intro q hrc;unfold kv at hrc
    have d0 : ((i0*45+i1)*90+s2) % 90=s2:=by omega
    have d1 : (((i0*45+i1)*90+s2) / 90) % 45=i1:=by omega
    have d2 : (((i0*45+i1)*90+s2) / 90) / 45=i0:=by omega
    simp only [d0,d1,d2] at hrc
    exact zL (jY hm0 hm1 hm2 rfl rfl (by omega) (by omega)) (by intro h;simp at h) hrc
  have hno2e : (!qg false 18 ((i0*45+i1)*90+s4) kk)=true:=by
    apply yt hg0.2 h3' (by omega)
    intro q hrc;unfold kq at hrc
    have d0 : ((i0*45+i1)*90+s4) % 90=s4:=by omega
    have d1 : (((i0*45+i1)*90+s4) / 90) % 45=i1:=by omega
    have d2 : (((i0*45+i1)*90+s4) / 90) / 45=i0:=by omega
    simp only [d0,d1,d2] at hrc
    exact zL (jY hm4 hm0 hm1 hc40 rfl (by omega) (by omega)) (by intro h;simp at h) hrc
  obtain ⟨p_0,hp0⟩:=h4' i0 (qt hi0)
  unfold vD at hp0
  obtain ⟨p_1,hp1⟩:=qM hp0 (qt hi1)
  rw [if_pos (by rw [zb];exact e01)] at hp1
  obtain ⟨p_2,hp2⟩:=qM hp1 (yA hs2_lt e12 hr3)
  rw [if_pos hneo2] at hp2
  obtain ⟨p_3,hp3⟩:=qM hp2 (yA hs3_lt e23 hr2)
  obtain ⟨p_4,hp4⟩:=qM hp3 (yA hs4_lt e34 c40)
  rw [if_pos hno2e] at hp4
  exact zL (vU hm0 hm1 hm2 hm3 hm4 rfl rfl rfl rfl hc40 (by omega) (by omega))
    (by intro h;simp at h) hp4
lemma ui {n:Nat}
    (hok : yYOk)
    {c:qE} (hcyc : qk n c)
    (hz_all0 : ∀ t < 5,n - 2*qA ((qB n)^[t] c)=0)
    (hcanon : yc
      (zK (qf c) (qV c))
      (zK (qf (qB n c)) (qV (qB n c)))
      (zK (qf ((qB n)^[2] c)) (qV ((qB n)^[2] c)))
      (zK (qf ((qB n)^[3] c)) (qV ((qB n)^[3] c)))
      (zK (qf ((qB n)^[4] c)) (qV ((qB n)^[4] c)))=true) : False:=by
  obtain ⟨hg0,h1',_,_,_,h5'⟩:=hok
  simp only [Bool.and_eq_true] at hg0
  set c0:=c;set c1:=qB n c0;set c2:=qB n c1;set c3:=qB n c2;set c4:=qB n c3
  have hc2 : (qB n)^[2] c0=c2:=rfl
  have hc3 : (qB n)^[3] c0=c3:=rfl
  have hc4 : (qB n)^[4] c0=c4:=rfl
  rw [hc2,hc3,hc4] at hcanon
  have hc40 : c0=qB n c4:=by
    have:=hcyc.2.1;simpa [Function.iterate_succ_apply',c0,c1,c2,c3,c4] using this.symm
  have hv0 : qO n c0:=hcyc.1 0 (by omega)
  have hv1 : qO n c1:=by simpa [c1] using hcyc.1 1 (by omega)
  have hv2 : qO n c2:=by simpa [hc2] using hcyc.1 2 (by omega)
  have hv3 : qO n c3:=by simpa [hc3] using hcyc.1 3 (by omega)
  have hv4 : qO n c4:=by simpa [hc4] using hcyc.1 4 (by omega)
  have z0 : n - 2*qA c0=0:=hz_all0 0 (by omega)
  have z1 : n - 2*qA c1=0:=by simpa [c1] using hz_all0 1 (by omega)
  have z2 : n - 2*qA c2=0:=by simpa [hc2] using hz_all0 2 (by omega)
  have z3 : n - 2*qA c3=0:=by simpa [hc3] using hz_all0 3 (by omega)
  have z4 : n - 2*qA c4=0:=by simpa [hc4] using hz_all0 4 (by omega)
  obtain ⟨hi0,hm0⟩:=yB hv0 z0
  obtain ⟨hi1,hm1⟩:=yB hv1 z1
  obtain ⟨hi2,hm2⟩:=yB hv2 z2
  obtain ⟨hi3,hm3⟩:=yB hv3 z3
  obtain ⟨hi4,hm4⟩:=yB hv4 z4
  set i0:=zK (qf c0) (qV c0);set i1:=zK (qf c1) (qV c1)
  set i2:=zK (qf c2) (qV c2);set i3:=zK (qf c3) (qV c3)
  set i4:=zK (qf c4) (qV c4)
  obtain ⟨hle1,hle2,hle3,hle4⟩:=um hi0 hi1 hi2 hi3 hi4 hcanon
  have hadj_ev : ∀ {ia ib : Nat} {ca cb : qE},ia < 45 → ib < 45 →
      qZ n (qL zg 0 ia) ca → qZ n (qL zg 0 ib) cb → cb=qB n ca →
      (qg 0 7 (2*ia) wk).testBit (2*ib)=true:=by
    intro ia ib ca cb hia hib hma hmb hab
    obtain ⟨ra,hra⟩:=h1' (2*ia) (qt (x:=2*ia) (by omega))
    unfold yz at hra
    obtain ⟨rb,hrb⟩:=qM hra (qt (x:=2*ib) (by omega))
    have hma' : qZ n (qY zg (2*ia)) ca:=by rwa [y6]
    have hmb' : qZ n (qY zg (2*ib)) cb:=by rwa [y6]
    have ht:=yU hrb (jz hma' hmb' hab) fun q hrc =>
      zL (wq hma' hmb' hab (by omega) (by omega)) (by intro h;simp at h) hrc
    rwa [zb] at ht
  have e01:=hadj_ev hi0 hi1 hm0 hm1 rfl
  have e12:=hadj_ev hi1 hi2 hm1 hm2 rfl
  have e23:=hadj_ev hi2 hi3 hm2 hm3 rfl
  have e34:=hadj_ev hi3 hi4 hm3 hm4 rfl
  have e40:=hadj_ev hi4 hi0 hm4 hm0 hc40
  have c40 : (qg 0 7 (2*i0) uC).testBit (2*i4)=true :=
    qu hg0.1.1 (by omega) (by omega) e40
  obtain ⟨p_0,hp0⟩:=h5' i0 (qt hi0)
  unfold j8 at hp0
  obtain ⟨p_1,hp1⟩:=qM hp0 (wG hle1 (by omega) e01)
  obtain ⟨p_2,hp2⟩:=qM hp1 (wG hle2 (by omega) e12)
  obtain ⟨p_3,hp3⟩:=qM hp2 (wG hle3 (by omega) e23)
  obtain ⟨p_4,hp4⟩:=qM hp3 (uQ hle4 (by omega) e34 c40)
  rw [if_pos hcanon] at hp4
  have htr5 : yJ n true 2
      [qL zg 0 i0,qL zg 0 i1,qL zg 0 i2,qL zg 0 i3,qL zg 0 i4]
      [c0,c1,c2,c3,c4] :=
    vU hm0 hm1 hm2 hm3 hm4 rfl rfl rfl rfl hc40 (by omega)
      (fun _ t ht=>by interval_cases t <;> simp [z0,z1,z2,z3,z4])
  exact zL htr5 (fun _=>⟨rfl,hcyc.2.2⟩) hp4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164736.lean#L6078-L6163 (via LTS Wiki)
private lemma gP : (za 7 90 wk uC&&vm.all (fun k=>Nat.blt k (1<<<18))&&vo.all (fun k=>Nat.blt k (1<<<18)))=true:=by decide +kernel
private def d_ga : List (Nat × Nat):=[
 (64,0xaeab5c6bf0106d471002806c01c795024758067640008d360036dd02c00009a010a1d67a09270a91d7fa646b9e91d7fa698096d8085091d7fa64696891d91d7fa69809abff6eb85091d91d7fa64696985091d91d7fa646aea01891d91d91d91d),(64,0xaeacb8cb8cb801876400a03601802e05a64166ac9c02c23065f0046eb22eacc234000643b6e6ca6a92369dd6bb20e0206c6aa5a0f6711cc066c9c85e21a8c00141c6786c9caa567103d6bc2406a00596910392326da658035c6682cad07466ce),(64,0x96882c8d6221643641ce501873f055cc8ad07cb7a182ccc8ad07cb94282ccc8ad07cb94272900603601c08a86882cb870060147af82cb870060147af8b584ab9e82c6651700aa6da89fd14cc88b586a94282c9428b5ca19698b5aeacb8660a7e),(64,0x1b4739c53648260dbb9296800319e7710bb76e701c647e31221a1b640224917660225a1b1c4bc66959246ba007220c561b6006bc6c9c01c69105d6d605966d05508a8688b5cc98b5cc9743a9b8b59c9b9e8b5cc9743a9b00086a8b580fa7e746),(64,0x86a7a1ad0a7f7cbad009c754b247a1740bd96f166b81d024740bd96f166b81d024740bd96f166b81d024740bd96f166b81d758ae2bd9ae281601cbea0009a56c1d16b0985e9b273992b88822265f6ff65821e8420366ca0021a884903adbaa26),(64,0x82c8b584a9c99c9b9e82c8b5aeba816fc9199b7a7e86a7a182c8b580f80fa7ea7e746d7d82c8b5aeba816fc9199b7a7e86aad09199b7a7f7cbad0aeb82c8b5a7ca7ea7e728a7fa7fca196982c82c877ac82256e700c73f011a810fda816fca7e),
 (64,0x6dca67921865f01a020645002198ddd0207f30bd7820b9a2d772dd966d031004ae3b29008ae1982da7ae198202000eae16ff6a0ae198264525c69f9e971b099ae392b66d011670cfe08a86808a86882c8b5aeb82c8b5aeba4c0988006fcaeb),(64,0xfd1acdde67967107d8e8994670cfebe864101e6eb66519a6f201c7af9259c801488821adad03464500221a65f01c02002072b1946f203e0208670dd9c8010d0a96e670cfe19ea7001a7afa0eddc01869f1740a265f01a0200247e7c4321865f),(64,0xdde6896c41b0dde6796c407da438911880b06a00fd18e08a00002287666519273a0206eb6a419608a65f01e0206d8dfd0787220062726ae23665f01c7af01e67101622a03e00c01c6710590048369600dd8ac72b19008a65f04002019c0b06a0),(64,0xcc98b5cc9743a9b8b59c9b9e8b5cc9743a9b00086a7a18b580fa7e74696882c877ac822191701473f055cc8ad07cb7a182ccc8ad07cb94282ccc8ad07cb7a19421860900266588ba18608a04668997d1920840446898d919e07e042689db11aa),(64,0x88822265f6ff65821e64177272b1a884903adbaa261b4739816018648260dbbd560319e771003607269c032667647e3122191701464022465797a6ba225a1b1c4bc66959246ba007220c561b6006bc6c9c01c69105d6d605966d05508a8688b5),(64,0x8b59c9b9e82c914170841010d14cc87a182ca810fd94282ccc87a19428b5728a7eca196982ccc8942ad0b240a064166a008034024c3507fd87c3507fd87c3507fd87c3507fd87000ae27a5ae281601cbea90089f6c1d166418166ca9b273992b),
 (64,0x66bd401ae98ed400027811ab0b26896591c0bc77d003066789c00421e66b9391b2006bc7aec87d07d6a5099ab690b647e31221a1b1b806c65797a6ba225a1b1bc06cd7b94b1b206c91701c1b66edc5669105d6d6059c6608a86882c81182ca87),(64,0x66517e0a2cb66c100a19a8ef03e6ca8d778119fddd7aedb11b273903a6cac8b1c4873c5388822866a6ff02401821caac6890021a8707c5b01a6520bdbe479289f6482686ac019648264dbb6e403571b055be67b1918172bb771902468d647223),(64,0x76f71a6688de71a6688de8b580fd7d82c946dfa76f71a6688de71a6680346607cb09c66a00c88f8b5a7ca7f6ce96982c946dfa76f71a6688de71a6680346607cb09c66a00c0346bab2409c66a00c88fd3cb17992024d3cb17992024811170d5d),(64,0xc9c02c710918172bb771982964722366bd401ae98ed401c4c8269503066700022766b71901c1ae00ec82640939d11d6508a86882c7ac82c66500823867c00c17caae01024067cb930dddfa76f946dfa76f82c946dfa76f71a6688de82c946dfa),(64,0x66bd401ae98ed401c4c8269503066700022766b71901c1ae00ec82640939d11ab665b75d09a010a1d67a09270aba7ba7afb036649b9eba77a1ba7ba77a1ad0968ba7942ba7ba7942ad0969ba7ba7942942ba7ba79429429429c502e05a64166a),(64,0x7cbc1ec1ec04e3d7cbc1ec1e07ead79436eb7846651700aa6da89fd14a76012938ca1aea6600796fe81eb9e71a04601071a04601000e08c0246580086bf0106d403605865f66a64071903491800e06e64166b719028710172bb7719829647223),
 (64,0xaebe3d9199b7a7f7cba76012938aeb78481e6cea7ca7fca1969784c049436eb877ac82256e700c73f011d880fde3da7f7cba7601293809c754b24c1ec1607e9b5938087643693e3702c99a938cc999a938cc981e746d7dc04e3d7cbc1ec04e3d),(36,0xc16c1607ead707ead707e9b5938aeb78499a9389199b7aeb78499a9389199b7aebcd509c800af30fd78481e74680f80fd7d78499a938)
]
private lemma ga : (qH (List.range' 0 25) (yz zg wk) ⟨[],0,0,d_ga⟩).1=true:=by decide +kernel
private def d_gU : List (Nat × Nat):=[
 (64,0x654b35932000654a1d6ba09c75407fd876f1d87710c1607e9b5938087643693e3702c99a938cc999a938cc9743a9b81e746d7dc04877ac822191701473f055e3d7cbc1ec04e3d7cbc1ec1ec04e3d7cbc1ec1ea76012938079cfe670cfe670cfe),(64,0x67cb93099bab17009c8000b9af523087f19a08600ebd3af30fdc04af523087f17c09c800af30fd932000654b35c04af523087f19a08600ebd3af30fd932000654b35932000654b3581e6cea7c969c04af523087f19a08600ebd3af30fd932000),(64,0x6cd7b6ba22581d6d722cd4922c8e064400700222c8e085e67100e22cd496c41c806cd7b6d86cb1c26edc56b8c05de1807d87d09d8076d6059c66c1607ead701e086dada1d02099a0206ca0a264178188fc0466500823867c00c178841010240),(64,0xb35d3cb17992024d3cb1799202422c6496589d1703188b20703bca099867004230d49006af90b9bcc21cdcdc507672348e0010821da4dfd84903a7681767fc6ff6a0a0f2686ae9e90021a86ed654b090207820118079bc710647e31221a1b1b8),(64,0x6279581d030918c1681e0a200c01287681e84ab9e81e86a00e08cafd87681e746a7e74696881e86a00e08cafd02067a7cb01208c64100cb3581e6cea7e6cea7f6ce96981e86a00e08cafd02067a7cb01208c64100ca1d6bab2401208c64100c),(64,0x69105d6d6059c6600cc5701608864100cb3501608864100cb351760a26ac9408830d91760a26ac9408830d9d1cd1cdb7d1cb8980f66e6df7d3c57d1c7ab69a9e37d39e3660ca10067ab7d39e37d39e37d3c57d1c8d469a9e37d39e37d3c57026),
 (64,0x1ae98ed401bcbc77d00306679d21780a466b9391ae006bc7aecd11d65647e31221a1b1b806cd7b6ba225a1b1bc06cd7b6ba007220c561b66edc5669105d6d6059c66647e31221a1b1b806cd7b6ba225a1b1bc06cd7b6ba007220c561b66edc56),(64,0x228768ba18e08400077d92619a07eaac85e8d778119f8ef03e6d867100169b18f08a79503a6c6004c8bbe49a583522ea74d4d2366ff64400d2686ac019be40060347366cb03d7f30396e40598e8994710918918172bb771982964722366bd40),(64,0xaea0188d401018e08a0000228768ba18e08400077d92619a07eaac85e8d778119f8ef03e6d867100169b18f08a79503a6c6004c8bbe49a583522ea74d4d2366ff64400d2686ac019be40060347366cb03d7f30396e40598e899471018e08a000),(64,0xbd96f166b81d9ab98e6e701cbb76e701cccab79d807b4cd4a188d6221643641ce501873f055cd4a1802e07a7ff94002e07a7ff94007e868cca99807c72f968dcb658998dcb658dcb658d8b969dcb658dcb658dcb658d8baea018dcb658dcb661),(64,0x224b6486717c0a080007571b22c7c20950d96fcaeb7b4998ba1ca1a7c9697b499886bcd4a18cd4a18877ac82256e700c73f01193d002bb86809ee847008224b6486717c09e79b07571b22c7c20950d96fc09c754b2402e07a7ff940740bd9740),(64,0x950d90fd02e07a6da6837af02e07a6da6837af670cfe670cfe07e86807e868ccacca01e07670a01e07670a7b47b4b79d80b79d8002e07a7ff9407b499886bcd46676609199b7aeb7b499886bcd46676609199b7aeb93d002bb86809ee847008),
 (64,0x23487f1ae07a00abd307571b22c7c20950d90fd998cd4a1893d002bb86809ee847008224b6423487f17c0a080007571b22c7c20950d90fd02e07a6da6837af998cd4a1893d002bb86809ee847008224b6423487f1ae07a00abd307571b22c7c2),(64,0x14c0a05dc9507d0062329d709d00a6520bd9076ef03165b0dd07e868cca01e07670a7b4b79d80998cd46676600ab69c647031667998cd4a1866500823867c64922991701424067cb93055bab16c0a080007593d002bb86809ee847008224b64),(64,0x7fd87bb7dd7667bb7dd76671860a60086670141840b4ac8173000a7b0186c164022a69592466022b640719aa518a0a6804db397d18a0a680485e6c400e18a0a680485e6cb0061a208877600e26e69819e0d600c0186710390047411d0054bda),(64,0x6896c400e9337ad6cb1cc06c65797a6d87411c66edc5600e67105d00a67107d0069e9d17b1b059680075c6607e868cca99807c72f746968d8b7cbc6f00a014876d8b6cea7f6ce969d8b7cbc6f00a01402067ab2402608076cb35c3507fd87c35),(64,0xdbb1b40729f3e3fb7b9f3665beaad8018925ba092be0465f81664500221e65f9827ae6991a567069c03b020867099ba06ff01864825c6acbb9710bb7dd7667647e31d6f6d76527b2640228d7b01c89c00421c91794b9337ad933649007002933),(64,0x7ff9408830951720aa7ff940883095af40dd784af40dd7ac784af40dd9c581ea7c9690189b89aa784af40dd9c50189b803e8639b89aa9d30346bad8f19c080cb66651a0b86006036c8f00278119bddd7aec2c835226a74a0f22e6ff64400d260),
 (64,0x7a7ba06ff01864825c6acbb9710918bb7dd7667647e31221a1b640224d7b01c9d21700aa91701c1c4bc664797a6ba007220c561b6006bc6c9c01c69105d6d6059c660189b89aa78402608076cb3578402608076cb3502608076cb357841720aa),(64,0x18c08e66a9e202867921c66a98202469f18c00e7079e202cc950bd26a7a7ba06ff01864825c6acbb919ea7001a7af665d3d1977070388bf925ba092b69f1780a266a982028821c4321c66a81602467921c66a98202469f19c707c5bc950bd26a),(64,0x8466a00803202c26e6b61b40729f3e3fbe864101e6eb8bad5e6a4d3d19308466aa9d766c2ce04aa40360241988af72b19808466a03c02426e6b61b40729f3e3f19ea7001a7af665d3d1977070388bf925ba092b69f1780a266a982028821c43),(64,0x6ba84ab9e1720aa7ff940178096cd70951720aa7ff940178096cd7095a0ba8dd1cdb7d1c8d482d644a7c969b89b247ab6cf73a77d7acbe864101e6eb8bad5e6a4d3d19308466aa9d766c2c88819008c66a008032028698178aae6ca002190006),(64,0x6ff64400d260dbb1b40729f3e3fbe864101e6eb8bad5e6a4d3d19308466aa9d766c2c835226a74a0f22e6ff64400d260dbb1b40729f3c2f918918bb70029246456df6890a276ca1d6d80a276ca1d6d80a276ca1d6d80a276ca1d6d80a276ca1d),(25,0xc9e37d3c579c59c5be864101e6eb8bad5e6a4d3d19308466aa9d766c2c835226a74a0f22e)
]
private lemma gU : (qH (List.range' 25 23) (yz zg wk) ⟨[],0,0,d_gU⟩).1=true:=by decide +kernel
private def d_gS : List (Nat × Nat):=[
 (64,0xc9c67a22b64071967a00700618a0ce69a97d1920ce7adac700b19a0807240047586d86cb1a002a054d5b6cb05d7f307d00aa26907680031df0b7970a02e066d8003607401c65886bde66a60746abde675496903607401c658b2503607401c658),(64,0x24d7f700865269171b055059df0710bae77618c93c196bad25a685194094a3e6ba192cf21b088703c86223003a00c01265900c22aa3e0188ac011bfb6e487d035039c71c1d94998e6e701c18e0a069087618c0acac8173000a7b0187b264022a),(64,0x18c93c00a19607e04268965200278119b07eaac6ca6ee00b192094a3e6d86711b407203e67967105dd11c71df0710bae77618c93c0041a482f67a18e0ce6791a06ed65475200a22a03c00c8f000e22a00003a6898ad0136bc220a3e01c8ac977),(64,0xd8002e06676b66766006f643e3701c86bb2503a05ebff6eb03a05ebff6eb86bb25de66a603a05c0206909380b3647647ce46600b3647647ce401886bde66a603a05c0206906eb03a05c0206906eb226a1d6492256e700c73f01118e0a0690876),(64,0x87618c93c176dec8c0c8f17adecc9465919402a0548c0018d11c71c1d94917372466c6f164000a6e900202418c0acac800716a7240926407e10220020246a417adecc9465919402a0548c0018d11c71df0076868b7970ab7970ab7970a02e066),(64,0xdf0670cfe18e0a069087618c93c19602005e8c0c8f19a02005ec946591b805c8c0014d11c71c1d94917372466c6f164000a6e900202418c0acac800716a7240926407e10220020246a419a02005ec946591b805c8c0014d11c71df018e0a0690),
 (64,0xdf000488766b002924758075899b7970a02e066d8002e06676b6676600758990746abde6754d780746abde67546ce9690746abde6754b2403607400601487618e0a069087618c93c00a19607e04268997d1a2dde6896591a8dde67965907dc71),(64,0xd14026b8600603601899897e21cb64975075d14026b86006036018026b86006036018bae77618c93c0041a482f67a18ecf29afc0200a22a00494f8f0012659835230a7426c6982386ff0109600110108d770303584703100865269171b055059),(64,0xa01e06caec0046cb19600a6ea06daec00a67105d6bc00226200c07dd17b1b059be6c6607e868cca99807c72f07589977f89999874c64a21c643699ce401c6c16806ef0516fca68e3701c88305197e21cb64975075d1499897e21cb64975075),(64,0x6891860d68611860d67ad6711a401ebc7643dd60027666c419e6e3bc7643dd6953e1807da43ab666d75d64016c0b0000640939000221643e3794bba56c119000a01e06caec89c00421c91776818a01a0ba68993386193300c64800293301019c),(64,0x9e27666c400cc099e9d176a5099ae36ff01c65b011710004ae303a768ae1bd919493c0069337ad93300c012ae18167ae6c400cc099e9d176a5099ae36ff01c65b0117100009f584c6dd02468d64318800a08a66b6e7c3f22389900a18601a0ba),(64,0xcb1ddb69a767228006034862d061a8078c02d0acbc00a73707600099202c19c080cb668d00ad5e9259c8cb1ddb69a767194098034862d061a8078c02d0acbc004ae303a76816a01800a08865fc5b1788417d19337ad93300c01216a02408865f),
 (64,0x64093987d07d71b099d65c1681e0ab89981e0abadc89981e0abadc89981e746d7d81ea68e3701c17409acd784fa68e3701c17409acd7051af499c7cb7ac784af499c7cb9c5784af499c7cb7ac9c5a8718a7e1080aac8ca18e7e1b869aa9259c8),(64,0x746a68e3701c17409acd7051a0ba8d7ab6447cbb897cbb8986a7ab6447cbb8908b66b992028769643c20d3cd8f7109180009f584c6dd8290006401700ae641c9c75822389900a1a20ba7ad6591c8c8264703266789c00421e66b9391b200ec82),(64,0x71019ea7001a7afa0eddc6d76cbbd166021d000b53dc66520162266ff010960db56f38ac0557e772b198ddd020782075a2d0068dedd9000a857106706d90026456df6440abadcadcadcadc8990009c99c90abadcadc84c6dd6456df644d7db89),(64,0x70ab2503a05c6a603a05c6a60460546a601009079503e7b809169399202cd3cd8fd3cd8f811d3cd8f19ea7001a7afa0eddc6d76cbbd166021d000b53dc66520162266ff010960db56f38ac0557e772b198ddd020782075a2d0068dedd9000a85),(64,0x6e775807269c03266701e07670ab7970ab7968206964071901419a020056776194a7519e0200568946521980220547766d607dd8109d06e86802e06670a02e06670a03605ed8003a05e70a03a05e70ab25042056bff6eb042056bff6eb046056),(64,0x6fa1b7b4998ba106f81d66006fa1b97e21cb64975075d147b4998ba1ca1a7c9697b499874c64a2206e701017409e800a6473e00800d0fd74c004d6e00a220b6471178273d075680d130fd97e21cb64975075d1400009c754b24a8700a64998e),
 (64,0xd274dbb00827069f7d2039016d0600e76718e0d600cd370590048d91ae07203e68978d00b1960940367f00046c41c006c0040367366c403d6e405dd11c7116867c0cccf60bd07e868ccacca01e07670a7b499886b914170841010d147b4d8b),(64,0xb0b09aa51860d67ad1860d600c1a001ebc7643dd600276667119a6e3bc7643dd695387d07dc70ab690b16cb0108e6419dc16a67c0cc0007d118e08877600e81593300c00c8a592623400494f0188d9270bcd23aa747d201819a09403600067a),(64,0x7203e689ac700b19a0940367f00046cbbe40040367366cb03d7f305d6e407d006a2668000d16867c0cccf60bd16cb0108e6419dc18c93c1b806864165797a0246a41a200e068641917024c71df016c0040aab098ca18c00a01ebc7917024170),(64,0x16e0000ef6ac00a23200694f01c97d270bcd23803c69a7d20121c00b200c835246a7428280419a09403600067a00d280dbb0101c80aa679a1103900a7d20350041c00b26797d205901665905501281518e0d69a48a500897d1a6dde689db11b2),(64,0x73e008757227719644225699ce4010abe73e00800daf40ddaf499ca7f7cb7ac76404267a09c754b249c50246f2b090200246f2b09020970c35ae27a5ae292b18200a66806b00c99202c66d09916cb0108e6419dc16a67c0cccf61740b6036cf6),(64,0x1a201606065fc9c024c719e7c16c16784784914174aae01073f99cd7878481ed7878481ecc0d78af40dd78481e80f80fd7d78481ecc0d78af499ccc0a7f7cb76404267ad7878481e728a7ca7fa7fca196978481e227719644225699ce4010abe),
 (64,0x73e00800dd1c8d482d6447cbb89b248d401001c73a66ac5b01c73a66ac5b970970970c35ae27a5ae203a660174bb76e7bcb6f31787fc03a6caad2a2618a0168e600c693dd6d026d60bd9e7000ae27a5ae292b1c006065f64797a0241707fc92b),(64,0xcc0cc0cc0d78a0b6fccc09c99c99c9cc0d78a0b6fccc086ab8974680f80fa7e9687ab644746d78a0b6fccc086ab897cb8d482d644a7c9698d482d6447cb8d482d6446ce227719644225699ce4010abe73e008757227719644225699ce4010abe),(1,0xb89)
]
private lemma gS : (qH (List.range' 48 21) (yz zg wk) ⟨[],0,0,d_gS⟩).1=true:=by decide +kernel
private def d_gO : List (Nat × Nat):=[
 (64,0xb19208c6490267d56a419802a04c7766d607dd8109d19609a6da8761940a4ac800b1920788340267d56a419802a04c7766d607dd81948a7b014b79682bfccd2cd2cd2cd2cd2a7b01486bde6754b240149b666a03a02886f970970970970970),(64,0x7d90d00218ecf20bd8bd66d03100019b00008d00c8446ea01c1940a4ac800b19208c6490267d56a41980220547766d607dd8109d172026078776194a751760260788946521980220547766d607dd8194819b00008d00c8446ea01c1940a4ac8),(64,0x7500418e0cec4b78a01c22403a7ad78a01ad0600ea0f19a0ce9a46590550046710101a2080776018c8b1a8cf201ed0600ec8b19ecf200c6c40590046c40061a608077600e6cb6411a70000cd00069a6cb0390046cb1a002a054d5b6cb05d7f3),(64,0x1940a4ac800b19208c6490267d56a41980220547766d607dd8109d19a01805e776194a7519e01805e89465219801a05c7766d607dd8109d2326da658665837220649c3e018bcc72101822403a7ad721016d0600e7671960ce7ad78118f0ce010),(64,0x18acf21a082f0102366da6587b20086a9013224649c3e7d376722a03a00c867011b1b9076ef03164d0796fe19609a6da8761940a4ac800b19208c6490267d56a49af04067965207dd8109d00a64906200e66b6e7c3f19b00008d00c8446ea01c),(64,0x20fab17bbaf499c7cb7ac76404267a7630277f000a73707600099202c19c080cb668d006b378159c8c502287c384700e006ddb6926590081940ce6796cb0358670319c8010d0a96e9180769b593809db04647a4e018c3507fd870041a082f67a),
 (64,0xda46711b200ec8264700a647025d0287d0bd6a50ddd65c1681e07b6fe81e07b6fe81e0abadc89981ed7d81e223a1b17409acd784f223a1b17409acd7051af499c7cb7ac784af499c7cb9c578466522e6da72600020fab17bb66522e6da726000),(64,0x22e6da72600020fab17bb66522e6da72600020fab17bb00086a7ab6447cbb8908b66b992028769643c209d30346bad8f7109180009f566bd408d62346c664422366b71994b1860a0bd318c8afe190128d9d4d2240206c60140086cbe1907d8ac),(64,0xb53dc665201622603a00c960db56f38ac0557e70042347be004af9075a2d772dd99e16706d90026456df6440abadcadcadc8990009c90abadcadc84c6dd6456df6447469687ab644223a1b17409acd7051d1c7ab6447cb8d482d82d010665),(64,0x22603a00c960db56f38ac0557e70042347be004af9075a2d772dd99e12326da658a0eddc6d76cbbd166021d000b53dc665201622603a00c960db56f38ac0557e70042347be004af9075a2d772dd99e17102326da658a0eddc6d76cbbd166021d),(64,0x18db79d30346bad8f9d30346bad8f9d30346bad8f2326da658a0eddc6d76cbbd166021d000b53dc665201622603a00c960db56f38ac0557e70042347be004af9075a2d772dd99e17102326da658a0eddc6d76cbbd166021d000b53dc6652016),(64,0x6c2079ad50597e705587b0751848af1ae006bc664700869c023dd766d0dd784026b8601c6eb7840040980008c0660728aea6600796fe91807e868ccad8b0aa01c6610aa01c6610aa01c658d8b7cbd8b6cea7f6ce0aa01c65807c72faeacb8cb8),
 (64,0x6440052886ac01d002cea03d0068b905d6d22686ac0190126cba507d207d00283609dc0a0bd26e6b67f301587d035d0a96e23aacc7820062387be7bd2426c60109d2d1691794b26c69870301625e68564800c1860886a3018014ce770305d00a),(64,0x6c40062727ef22e00003a68927277c67105d0041920d6c4b240d4a26e7122467be27271224a7be27671224269802685e27a6ae1d287303a85e8b90081ac09c0367f000c27a6ae1da06c03c68928664600b1b209c0367f000428a0081ec066816),(64,0xd6c27c698248a8c8600150208d7860a5088b0359600550108d77030798470759ee87b09968d1a006cb8dcfc7b1710cc7983a496ba07366b00c8446dd75822900a66b6486ea0209d1b376a92386c66bb20e0206c6aa522c9d46ee00b22ca3e6ca),(64,0x69a26cce86bc234000c9388b0226ee013242d6c27c698248a8c8600150208d7860a5088b0359600550108d77030798470759ee87b09968d1a006cb8dcfc7b171087d242acc8f06982626642406c669a26cce86bc234000c9388b0226ee013242),(64,0x2426c669a26ece86bc236000c9385f01a79e013244d6c27e69824aa8c8b901501826869f8b9a5085f03525864505500826869f7410798f0075b8b18a0120748c001c87b0b91848af1980748c001466d0dd71087d242acc8f06982626642406c6),(64,0x32028698178aae6ca19409e6518e202026e6b61b48879a5e3f230acc9d1b37d8cc2ce04aa40360241988af00423a0008e201826e6b61b48879a5e3f230acc9d1b37d8cc2c66c228d6ca0f22ea8c6710151b48879a5c2f244acc8ac00a6c300e),
 (64,0xaa7d5876178096cd70951720aa7d5876178096cd7095a0ba8da0ba8d8d401066522c69072616c0a080007566522c69072616c0a0800075a0ba8d8d482d644ca1a7caeacb8cb8018b89aeacb80189c5230acc9d1b37d8cc2c88819008c66a008),(64,0x8d7860a5088b0359600550108d77030798470759ee87b0996651a006cb8dcfc7b1710cc76ba07366b00c8446dd024cc776b6df01002208265f01c7af02208265f01c7af02208265f01c0206d80a276cb3502208265f01c0206ba84a9c9b9e172),(64,0x226ee013242d6c27c698248a8c8600150208d7860a5088b0359600550108d77030798470759ee87b0996651a006cb8dcfc7b171087d242acc8f06982626642406c669a26cce86bc234000c9388b0226ee013242d6c27c698248a8c860015020),(64,0x228d6ca0f22ea8c6710151b48879a5e3f230acc9d1b37d8cc2c66c228d6ca0f22ea8c6710151b48879a5e3f230acc9d1b37d8cc2c66c228d6ca0f22ea8c6710151b48879a5c2f87d242acc8f06982626642406c669a26cce86bc234000c9388b),(64,0x7d0066c40797f309d7820998076ef0b965b0ddc1681e0a202065881ea7e96878400409abff6eb81e96900409abff9380a20206610a2020661aea7d3c5776400c03466008b66b6d9d0276400c03466008b66b6d9d02230acc9d1b37d8cc2c66c),(64,0x86670141848af006ba57b200a22c9dd6bb84322c9d48d92366c66bbaa62349d42666ae23e6c66bb6cb00623c9d426e6ae2449dd6bb2727122449d427664600f1a20886e8ce176b85f1ac03a04cd5b8b903d0067d2a507d205d006741874741),
 (64,0x66a022000a51d2b00b238d35022000645bf500f19a09cd350228bf008d2c00b240008ce1b5c27664600f1a209c008ce176b85f1ac03a04cd5b8b903d0067d2a507d205d00674187474107d0066c40797f309d7820998076ef0b965b0dd1860a6),(64,0xb8dcfca2871001a06a7d5795024028710cc7983a496ba07366b00c8446dd024dc7dd101cdc7dd101c17066909c69fda30228bf1848af006ba57b200a22c9dd6bb84322c9d46ee00f18a09c008641657022000a51aa62349d4ac700f19209c646),(64,0x272712248d4a7d202225c646013240008ce17d327a698246a8c85f01902025c69f85f03d0027d2a5083605900a6c407900c25c69f6c409d7820996a50b91980748c001465b0dd0128876badcf02000e06e64166b71902822e69f6586651a006c),(64,0x9d427664600f1a209c008ce176b85f1d806c03c6798b903d0067d2a507d205d00674187474107d0066c40797f309d7820998076ef0b965b0dd0041980746badcf02023669f65887b006234d4a67100e25cbcd22404069a266ce86bc22c71e6ca),(64,0x8ce17d3d4d236a8c6cb019be403c6796cb03d7f30396e40598e8806a287101860a60086670141848af006ba57b200a22c9dd6bb84322c9d48d92366c66bbaa62349d426669f6541a707eaacb5c6cb00623c9d426e6ae2449dd6bb272712244),(20,0x7ac22e69f6589d122cd4ad8cce72367beaa6238d4ac8bbe403c644013230)
]
private lemma gO : (qH (List.range' 69 17) (yz zg wk) ⟨[],0,0,d_gO⟩).1=true:=by decide +kernel
private def d_gQ : List (Nat × Nat):=[
 (64,0x288ba5078a05900a6c307900c8d76c309d7e709987b0b968d19007cbda0147157100200746badcf94d06e64166b71902802806c01c795024024918cc76ba07366b00c8446dd024dc7dd16ba06d64300a66b6486dddbc088641020020cb8018),(64,0x230008ce17d3d4d236a8c6cb019be403c6796cb03d7f30396e40598e899491823869f658782006236d4a2646ae19e0c266423c6c669a268ce86bc22e71e6ca27471224ad4a88b0226ee013242008ce17d327c698248a8c8600190208d786003d),(64,0x6ca09676b66766074696800409676b6676ca09abff9380906a600409abff938c5c65800409abff9386ce090754c5c65800409abff938e1baea660e1be1be1be1baea018db722e69f6589d122cd4ad8cce72367beaa6238d4ac8bbe403c644013),(19,0xe1be1be1b09075484ab9e00409676b6676600906a600409676b667)
]
private lemma gQ : (qH (List.range' 86 4) (yz zg wk) ⟨[],0,0,d_gQ⟩).1=true:=by decide +kernel
private def d_bB : List (Nat × Nat):=[
 (64,0x76bc936c4bd115201a64808400105f0046dd6c41e16e42012287f20d90fd6db0000899a7b1801f01adce048b3303267a055a35b1801f01ab6e048baa048baa048baa65c09f02e01a6c065c09f02e01a6c0048baa048baa048baa048baa048baa),(64,0x2bb86800048d72309dd7366ee00b64c16d0000b503279201c26869014c02e03604606401822c8ed0b50d96fc037d2f0819a700ad3803900402c78bd2f08366c64903db6e93d002bb8680134e2bafe132d601280120ca76bc9367112c0120ca),(64,0x8366c64902101adce74c004222036649662119b5409d640641047ac502471178273d075680d130fd74c004222036649662119b5409d640641047ac502471178273d075680d130fd74c6b316f6470a564a032000667bf816fde16c0df80fd93d),(64,0x6ee173de16c0a2b6d620173422112ce2bafe12ad6000a12e0e800877200e65200e1320ca76bc936c3008671ad51e100c652201116cc201016cde07f06ef199734221727d2f0819a700ad3801d01ac5f78bd2f08366c64902101a004758055d2f),(64,0x187af048d0f01a00e0187af048d0f01a00e0187af048d0f01a00e982768b5207ccfc0206ba02f0000899a7ddab6e00ab5207ccfc020768b5207ccfc7af65c8f197397397387001012ce2bafe12ad601200120ca76b03cc8f1240120ca76bc93),(64,0x120de46ca1706690d87f0b2c1e122a8a68830fd65c97397387001065b65b65b0041740a6004afe8c900c11206008002403e6ca6ee17390c9aea1322865d1997831b90dd65c973973973973973973870010048d0f01a00e0187af048d0f01a00e),
 (64,0x46ba055a35dda0046ba055a35dda0046ba055a35dda00401c65c8ab11cde401c11cde466066217179a081693699045ac5030120de46ca1706690d87f0b2c1e122a8a68830fd65c8ab11cde401c11cde466066217179a081693699045ac5030),(24,0x78ba35dda0046ba055a35dda0046ba055a35dda00401c048d0f01a00e9826ba055a35dda)
]
private lemma bB : (qH (vm) (kv zg) ⟨[],0,0,d_bB⟩).1=true:=by decide +kernel
private def d_bD : List (Nat × Nat):=[
 (64,0x24680d136fc0560000926dda1d02011600008000206e018dc9020194a7511000008406e018b00d8109d74c004d6e116b75094641cf9038024680d136fc0560000926dda1d02074c004d6e00a1160000f4cf903801c71178273d075680d130fd),(64,0xdd00405a00007c000766dc90247fb00e16a02607e00cb0019ca7511800008406e018b0019aa7509d734116cb31fd00404e0000847d504601c74c004d6e00a1160000f4cf903801c71178273d075680d130fd74c004d6e116b75094641cf9038),(64,0xa02ec5b641640037dd717e7fc03a6d700417e00a6810606416400370029246c309d7e70998c96c122126573421201475e00417ad0f02a0187af8c96c122126520c01475e17abaa73466d22166565b65b0081120600800247526c17836ef1b9),(64,0x9c8000b98830d966500823867c86111eb7e01cb0082186726a7a724067cb930dddfa7516fc056d9a02420c01475e17ad0f01a00e0187af73466d22120c01475e17abaa73466d221a22d9a02473421201403864917a7fc7a517a7fc92b7ad17e),(64,0x76605a00007e766dc97b8056d9a024a9e078000018668dc902405c07a6c69000326ba056d9a82900823867c86111eb7e01cb0082186726a7a724067cb930dddfa76f20c01475e17abaa73466d221a22d9a024782008118b7e01c0167af87b17a),(64,0x6410200387b805a000086020002a1d7b8056d9a024782008118b7e01c0167af87b17a09c8000b98830d900005a000086020002a1d7b8056d9a024782008118b7e01c0167af87b17a09c8000b98830d9a22d9a76605a00007e766dc97b8056d9a),
 (9,0xc80207a6417257ee05600807a)
]
private lemma bD : (qH (vo) (kq zg) ⟨[],0,0,d_bD⟩).1=true:=by decide +kernel
private def d_gq : List (Nat × Nat):=[
 (64,0x17cdb498bd1d78b648d0b9da66c7b800ddc3c5fd1d78b648d0b9da66c7b800ddc3c5fd1d78b648d0b9da66c7b800ddc3c5f72764c05d6ed6db77f6d26430147650169df002ac50407d8b728c3930b2d01764eb0a7d8b728c3930b2d01764eb0a),(64,0x41fd0b909617a0686490d29d9e2e0166a90da046000145a1a21e778bfb174dd4dbe73d22160d132b4798bcdacdacdae3a6db77f9a66f97650017fe029006ac50407d8b728c3930b2d01764eb0ad1d78b648d0b9da66c7b800ddc3c5fb91076),(64,0x6003dde2886467011bd64c08566c02e01ab6e28e8a603a2847ef0062a800c0950546712200960085c902a94c80401c6491d2048dca0b50d90fd2a0dce092d9d13d05c6da01c29ea6524467d01e01607617c951242b1302026a69fbcf201288),(64,0x2228400c026284698daa05667103c94c01600b00600700701100d01100200700a00b00500100a01500e00900701100a05300a05700a00500a02700a02f00200b00204bce300a001002057007023ce3ce301601f0010159d200101d004da6001),(64,0x21e778bfb174dd4dbe73d22160d132b4798bdeacab8c91e2d22e2726464502065422400c6eb26264500a0160ca9e5a5500c03a87800805ec5f28a0040226cb288645b0400102165165505779104fb3c05ba2f03b67c6850400222846982a869f),(64,0x8140202848a60302847ef00629e00c09504a6712160960085c902028464600d0166de67a69b0c31087e30460080280b50d90fd296b01092d9d13d05c6da01c294a6502026a69fbcf2012880041fd0b909617a0686490d29d9e2e0166a9122bba),
 (64,0xb00600700701100d00f00a00b00500100a00d00200700e00900701100a05300a05700a00500a02700a02f00200b00204bce300a001002057007023ce3ce301601f0010159d200101d004da600100600307803628864603964019264c08566c),(64,0xb4798bdeacab8c91e2d22e2726464502065422400c6eb26264500a0160ca9e5a5500c03a87800805ec5f28a0040226cb27e6456f900102165165505779104fb3c05ba2f03b67c68504027cc4829e69f01828400c280c48da904c67103294c016),(64,0x8c901607604811c01406601896511ebba21a7789ee170dd4dbe6a5221132b4798bdeacab8c900627a69801412c048a2402600202e01e6c600010617600c22e67d32122667d95007617c951224b1396511ebba21a7789ee170dd4dbe6a5221132),(64,0xa6900c65422400c6eb8ac8880ca9e565c0816ea04600402cc46c430c600405265c08184267a046004a0dd2d00764017e64c08566c81402023e8a6b571fd0b9bfb174dd4dbe73d22160d132b4798b6b20f79a6c4a66c040698030cdacdadeacab),(64,0xcab8c91e2d22e27a6900c65422400c6eb8ac8880ca9e5a5500c03a87806800402cc46c430c600405265c08184267a046004a0dd2d00764017e64c08566c81402023e8a6b571fd0b9bfb174dd4dbe73d22160d132b4798bdeacab8c91e2d22e27),(64,0x64024a250468b86600810000ef9a6c4a66c040698030cdacdadeacab8c91e2d22e270061300489e864102e6ea024016b1d7570697d77b903365c06974f05b68964aa0d270698122bbaad934521e778bfb174dd4dbe73d22160d132b4798bdea),
 (64,0x10a004052000054038957034c4600e26a6ae00c64910a058000054038957b5d15011c67978a201b571fd0b9bfb174dd4dbe73d22160d132b4798b6b20f79a6c4a66c040698030cdacdaa250468b8018a250468b801803600405202c0ee660004),(64,0x6861c8c311d870d00b05cd301176ca64700f67802973703412ed6016c95902c6ea0146ef22160dcda00010a02003600005401202265fdcab5210a02003600005401202265fdca034deacab8c91e2d22e27a6900c65422400c6eb8ac00600c649),(64,0x6780fd6439817619df6408b8038a250468b8018a250468b80180de14875e12ad600d813279b66d2216470afa5d6bc01403a648d0ba5466a99e035a54dc3004050d1d78b648d0b9da66c7b800ddc3c5fd1d78b648d0b9da66c7b800ddc3c5f1da),(64,0x6408b80307690001496439810446408b802874c6de00201e0060106dd1110a200e00102b71d0348c900600216a7420466ca659a1202a7276480010cb6680956d281281266900181200503e64604071121467d73d3612287f21329200fd68f733),(64,0x10a56d28128126698128126bc03e6460406d321067d6a53611329206fc05d77e8c393078670b017d2f00fa3d0407690001496439810446408b80286b20f79a6c4a66c0406980307690001496439810446408b802868f73379a0ff643981044),(64,0x21c7782307f20d91369206ef3856fc05d6ed98478670b0157c900fa3d040d30173761909acf024b9107617cdb498bb9107617cdb498bb9107617cdb498bd30173761909acf02474c6d165ac441af66900102b71d0288c9a120267276480010cb),
 (64,0xfd74cd746c100807acab22a65d00c97dbb8782006002172742046b5caa600e11e0140329e864104e6c60106590140120ba052c6b076b6e00ebf512e6690ce05e79297f741345008d2b0096400c87910490040056ed66c05e00664002cc00201),(64,0x65d00c97dbb8782006002172742046b5caa600212a0140329e864104e6c6010659aa50c6052c6b076b6e00ebf512e6690ce05e79297f7413450086cb74f0081200000490040056ed66c05e006640030c0020121c7782307f20d91369206ef385),(64,0x166bc01204e004048282950d2ca3201d006699233db36a0280bd608c16607c01022268446501027269fce9489280a650106c42427c20b508a17a0686490100b466904265c0e7bd826e6ad2187780d960d6ef3850fd74cd746c100807acab22a),(64,0x1380b019ce39780406706b703772400004765701380b019ce3978040e3a98478670b0157c900fa3d040d30173761909acf02474cd746c11e2d22e2700c97dbb878201007a04811c0140667d3659012ac700700669f69900c0d27e36a297a066),(64,0x94d9d19b6da01821c68446500ebf50d40001290706da7d374148900826a6ae11a65c08900005e00494b6cb34526e6ad2187780d960dadd6fc05f647173761909acf0241dc0148da0c60fe7750620141f068466d4a96706b7037724000047657),(64,0x7aed2b00d00216c90c9ae6dcc951e17f320122c7f20d9add0fd74cd7420e67d1e2d22e2700c97dbb87826de65e1156696b303364c0990016f703700402cd3700e6ae11ed9d08403a02c02408a17a06864966201b6bc6541d781800c86326e6ae),
 (64,0x1c06801882121867d8d8341210a21b933651f401274e0d4b97d30173761909acf024a250468b8018a250468b801874cd7420e67d008843bb871b138e2bafe136d6001007a04200404e0000d776c05e792771ac700b64864816c64c0859ae004),(64,0x104d00201d0460010a799ec4900106597b00203500181281201b7650166b30541329200fdd7275b6470af77e6a39c10676d501369901d657a308b804475b6470ab68f6a39c10676d501369901d657a308b804475bb8f008208a21861bc7170),(64,0x5acf403202020a8080ca9916600e018e00c4c9acb11abba711385226a37662053cde0ef99e65c0138a16f900a6400381329200fda93c33ade69616202205acf403202020a8080ca9916600e018e00c4c9acb11abba7113858c981200200a765),(64,0xbbd6f999703400e8ad0d29d9e2e0086c300811abba21e7782027737113858c907c642a9d059c9b0486c61329200fdd7275b6470af77e6a39c10676d5013020657a308b804075b6470af77e6a39c10676d5013020657a308b8040ade696162022),(64,0xc96510536f9002a0caa22686980c083704c0000cf070004667b271fe7738c907c642a9d059c9b0486c61329200fd75b6470ab68f6a39c10676d5013020657a308b8040a93c33ade12ea0a26a6dc00c16202205acf403202020480865501d6d1),(64,0x79e66201f6d1057b50058b657ee85f01611abba00285f3452287780047030080c083704c0000cf0700046672706ad2027737113858c907c642a9d059c9b0486c61329200fd75bd72adedb316202205acf4032020200808662a3294566204d002),
 (64,0x28269f2a0bd8a111bd19d05558522a68444123e67d2fd2880042646452860040752488a6258645b580991f06861dcd2721cb132308ed006d6e22ac725ed0fdade12ea0a26a6dc00c16202205acf403202020480866201b6d1bbd6f9997034012),(64,0x647a3000205827477828465d00200300202b67800fa0c00275705d6d50a373399e00206b64800202b0010297659da640ac50541909200042ae69f01164a64703b6d564d02365c0337b90a164c04302e64800204002029000830125c67d321022),(64,0x20216510150040030020070506950196de00284f04764a0020458e6c4964e00202b0106f97e8002068a5570e03b6d564d0237e30001219e00466400066e700164a00202164797801b00265a64d01b6d184003f64a0020458e600201d00203d),(64,0x24079d0410066b215701668b643db302822c6842186860020421d205802601421668627a64527a64527a64564c1b1de16dc6411ae0a60460147cf69b18d99d0490046ca6ba01f006a6f757105bd802c9ea00002703404026e69f00764a002021),(64,0x6861dc68606a008166afa87b01216a74200cb0023277a01b006d3304f0028721058a164301499703c21e67d1f268602022203666400e7ef15c0040ae01002602401826a69f009d41e15055b0465c03565e04dd799e0a12b6d7659da640ac505c),(64,0x80088b89c01600a06e00a08001200a04c64006a99e01703c6b000804400a88b3251fa6861e6d2700278a34522277821e7448f36558ec058b650206da6da00205200c83502607004c00006ada301603cc580080541fc7e5210b13e000fd74c1de),
 (64,0xc725ed6fc94486474c00616a74200cb00d6200f006d3304f0028721058a164301499703c21267d00e0c29d922079d69b0116d1bbd6f9997aa19376620196d1057b508a1b6577178a1fc70d66292800664c06d654059ddfd7964c01703cc58781),(64,0xd0f1560580266d829c6466620456d508500014f07200c6d82a064604b6d508500014f07200cda02a0008469002ceb4892327e524677825a7f216492023a744288e0b00c7d21bd27c004258645b5807523c8a61ec6861d8d272308ed006d6e22a),(64,0x23c67d69f00403615e08601a04802025865d00603416a7420466ca290e1475714b79a03300409f00104be0daa828c71200764800400300400599e7650000ef669004874033008001da107f00400399f00401d00203d7936400500142886ae046),(64,0x68687b01216a74200cb0023265d1ee686b637ef15c0040ae010026aa826a69f6be00f00200ba0c64705d86d03b00287200f6637249df00206b0020137d003173600166900464800206400e2766ae03615a6bc01e6f50340306c628ab620e29d9),(64,0x3802c02826a69f0280c076e0a866a01a04e0300266cb1bd28a00402c65228800407500485f2467f223e65d6c00b4aaab5207679502204604014a9200061746bc09c00004a0006dd6cb1e12308a693e099e006fc944c3374c1de6861dc6861dc),(64,0x99e99e99e99e00401d66c028002a6f05882869b09bd188e669f001765765765da101f66c02864903cca574c00616a74200cb008c9008d6e0160b4024058b5207679502200c03803c00c7670ca76e0a866a06a02800627a77c0de024108795030),
 (64,0x65e655bbd6f9997aa16c300864600700205201802e07004c00006ad3801403cc5800804cad53657113856d16558ec8a1b650246ac06c03a00205400a04c64006a79264001403c6b00080481f47e50fd79a09b6d264700d6db8c38e669800199e),(64,0x6ad6e86d508500014f07200cda083646920868446594a48500a65273d0991dc6861c8d270fdd72ade00678d0116d18ec058b657ae671d511f668469966206db7266904664004ad79da364067a03dc5878104c1f47730fdade00e0ba9d9acb00f),(64,0x67ee28869f0016de00200f002b5600700800700207100402f00404100202f0046be04399e00406b00a99f005b6100200b00403d00800100801572b003648060002bcf36528889201001a0001d0058026018a6f0196d1c42157058b6502827e),(64,0xc54e1204825e6ad0fda93c33ade1de68600cd6e00600608004402a9e004a6ed0106430018120179536970046990502706516620136d1c42157058b6576626e6856e86d508500014f07200c94d0da9d928a00400e01201a0000ac66910c0586ba),(64,0x8a1b657666711fe7e51f668469966206db7266904664004ad79da3640052c587810481f47730fdade64600700205201802e00a05c054004066c4a781c6564101b0080506d16558ec058b650206d566206d6db66c77e6a364706b76589c648b74),(64,0x488bf1fa8087a36d1bbd6f999703400e78d0c89d92706adbfb64065466206d65c0176db640006042d79647820043c5a69904c2147781f87736ef3850fdd7295f06db7279a047b7499e8e6d38013040657019006640044ade00678d0116d18ec),
 (64,0x126ed9306d204664004ad79c4a0526570197810446a54a91f47730fdade00678d0116d10570001798a1b657666711fe7e51f668464165406d9306d204664004ad79da3640052c5878104c1f47730fda93c33ade124a0a6c10deddf7697f0006),(64,0x67165466206d9306d204664004ad79c4a052c587810442666ad1f87736ef3850fd75bd72ade0daddf7697f00060488bf1f680800d00465500300205766900203f002833047765ab100600100206b76500375005399e0040176990076400509ee),(64,0x422867db582b9220a21008bca2dd20401274e2020008522fd4854a54c90fdade124a0a6c10deddf7697f00060488bf1fa8086620116d1bbd6f99970340126ee6620156d1057b50058b657ee93701b6d1057b50058b65028ad934521e778004),(64,0x74e385b8c1e11e4d22d271f8a661340ee75e2010fd6651300420c27261f6808003130727648c69669022d380350080301f4da525e694d3905f647173016b7800c0241f86841fe6840021e407c00c1fc68421a67d008218a2186100e26600c27c),(64,0x81265505b004028c4769900b64100d0bc6e809400008f647757047008b5dd2c6f714572700409f00104be0d6d8d2e013781145727004073000bc504700664076627e6466f717fa2466c69905b0086dd8b932500285f345228778c464c90ec134),(64,0x6d264367203474c1380e2690afe1360ee75e85e06c0b603600405401201602803e02c1fa6841e670d66200b64107865c05d6d503500206667801901401264101f79277625e6fd17f00008fa5500104b6dc22267d9d26410dbb66001095769001),
 (64,0x6d26438b80406edbde9df6a372764c067c54a1f6d26438b804005c06c00a04c0120280666c60160186410200388a20000a772764c0676f90286d26438b803404210406690002a00002664102002c7338c57cd75803d79a0b772764c05566c040),(9,0x6edbde9df6a372764c067c54a1f)
]
private lemma gq : (qH (List.range' 0 33) (vD zg wk uC kd kk) ⟨[],0,0,d_gq⟩).1=true:=by decide +kernel
private def d_gs : List (Nat × Nat):=[
 (64,0x59b049846a3d799e00016be0236d2640ac504c01693713dc6b66c05ebd623467d2dd01a671e1c17d64709d646041b6e27c00419905558521e67d2fd00478d177de16c06e41bd2288a6099dff94704a67a05764ce0f1150166d56f7029731038),(64,0x320201fc7736a560d2220146a0222a520fd16e74200c0166eb7fb68068068000464415c78109c00c689020a516a902578bb047e37b90fbd0302866b01664000604022067d1f468600201e1d20580260141f268696096096000266200764c872),(64,0x2c2127e50040c800101d03a6e80c006072b024ad944520668444100478d177de16c06e41bd2288a6099dff0007578ec76168b73102c68d1f068466d4a58ba01a15c0620380460186d300817e07a01c64104601c1fe684002004178bc6034012),(64,0x9fa9fa16e74200c0166eb7fb68068068000464415c78106275e689020b5d6a90256b215701668bb072080686fd01f76900014f05cacf02000e0d89d923667d0080d866904265c08b05abd823474465e023b5417901668b73102c6e97338c57cd),(64,0x6690ce05e79201c01427abcd1946d509a00004a8bf29400421068629295e01285f20100a8b9345010086166afa28279c22c7782407f2224744146920cdeae70c2837d0765c08b05abd81fe7e51ca01298002623a779121d3317376168b73102c),(64,0x8a6099dff9fa94704a67a9448649fa9fa65b1e070d66200f65405b65e04700266204d0020c901aa5b9d8002a0c04423a65d0120c49d922667d00a1827420246eb008d2c7fe701bbdcbf65d7d20221de878d5802b733b508a17317c327e6ae13e),
 (64,0x166eb7fb68068068000464415c78106275e689020b5d6a9b620bc0860aad0c7020c807eb5207a65f02200cdc903400a0c80586e80ba65f00405e7920306ae0bc0860aad0c7661226e8126a1aad932521e67d32100478d177de16c06e41bd228),(64,0x576e866b69301a68b00464804c68d00e0a605805c05601c79501e04c034ca59fa1da6860081d88788610c0aaa036de879501a02c0200408211e86868d85c91e0878b935ed1c401298002023a77994704a67a944c3364b0f00149fa16e74200c),(64,0x6fc75794500b65e043b3c06f8a19d871603c6b3ae70b4837d0765c0e79a966d4a9d480081f08c3d58ae70c8008124bd46a54a91dc0128da07aa798b375bd480081f08c3d58ae71f88c3b934a91dc0128da07aa799fa79a0b564704900264d65a),(64,0x75b95f75794500b65e043b3c06f8a19d871603c6b38ecc330b4837d0765c0e79a91f07e5ba28ba01a15c0620380460186d369817807adba03201c1fe68400a0c09d98216c912805406603200004602026a892086a796a560d2220146a0222a52),(64,0x68629295e01285f20100a8b934520087800828279c22c7782407f2276892146920cdeae70c2837d0765c0e79a9d511ca01298002623a7791218b3d728b395f75794500b65e043b3c06f0589d87160386b3ae70b4837d0765c0e79a966d4a98b3),(64,0x70d66200f65494566204d0020c96510539d8002a0c04023a65d0120c49d9278b621827420246eb008d2c7fe701bbdcbf65d7d20221de878d5802b733b507cd03000c27e6ae13e6690ce05e79201c01427abcd1946d509a00004a8bf294004210),
 (64,0x25e6ad98b120a0a828d3a05f64706d000105016909acf7ee6a96be05f64706d000105016909acf02820c77898b70995f75705b79a03bb3c87464d0150026470539d87160406b3ae707803a6b7073000070bd866d4a9709a93c338b375b65b1e0),(64,0x28a0042666452887a72028aa010d2b0d266904265c0e79a9e2e2247782387f214292008aa7973d60d6a53852220146a0222a520fd120a0a828662977bbdcbf03800ea7a977945820043b3c06f8a19d871603c2167788f3ae70b86b7bc80729a9),(64,0xaa69856b706b64107600802801eac700f66c6ea053b3c87406165709b00001e64800101364a002040020d2c00b64402d01e14089c06a647cdbc5465403829800465100a00a00e0340160de04889c06c054000640014654044296a6501e836201),(64,0x8a19d871603c2167788f38ecc330b86b7bc80729a91f47e598bba2665128a0a6d300e01a15c06203804601871100800817807adba03201c20268488917e0660326ac03802423665d00617e7420240206ca26e7121360140329e864104e8bf014),(64,0xd728b3ba212aa0a73d0e4ddf7697f00060488bf200808655d9bbbdcbf03800e79e0ce9d9a390086c2008116bba21a7781fe7736d33857fb078642a9d059c9b0486c612e9208b3ba2120a0a828662977bbdcbf03800ea7a977945820043b3c06f),(64,0xd480081f08c3d58ae71f88c3b934a91dc0128da07aa79709a93c338b375b12aa0a73d0e4ddf7697f00060488bf200808655d9bbbdcbf03800e79e0ce9d9a390086c2008116bba21a7781fe7736d33857fb078642a9d059c9b0486c612e9208b3),
 (64,0x6c900105264166000764004c0187d264165401500207664903f67c08c0027500676400300286406d700004c0167d22012860042626452847a727c0041f8686b585e923c7f21469206d2b541798640c26b7bc80729a9d516c11dc6866ef60d98b),(64,0x2012028aa0106cb0d46b7bc80729a9e2e2247782387f214292008aa7973d60d6a53852220146a0222a520fd120a0a68d6f80b665c0cd00007072b02423a65d0061827420240206ca27269f01f9d201a05400005800205589c00105300506d000),(64,0x7d200165a00f00102583700169b0f764c05399f00109565766203900a640b6428469f00b76501700101d05600201505804299e05300507300205901464800481204000828c64614bc6b66c05e0086d728c00832500a94c5cd0147d2345014836),(64,0x68488917e0660326ac03802423665d00617e7420240206ca26e7121360140329e864104e8bf014aa69856b706b64107600802801eac700395072405277e78b64c0539d264109a00001e01865404801627271214c01c02a00009965f04e6c6016),(64,0x140329e864104e8bf0166a901779473378b002a4bcbfa0d937023733b507cd02cad934521e7782327f213c9208f3057000179c330b86b7bc80729a91f47e598bba2665128a0a6d300e01a15c06203804601871100800817807adba03201c202),(64,0x60488bf200808d3a69b9458740c96510539a6002a0c0400042686980020bc65c0cf070004667b271fe7736d33857fb078642a9d059c9b0486c612e9208b3ba2120a0a68dc430b665c0cf07000466723065d0061787420240206ca6c3006130),
 (64,0x66201f73378b002a4bcbf0380127bd662023733b507cd7717d2016116bba0027d23452247780046c30080bc83704c0000cf070004667b271fe7736d33857fb078642a9d059c9b0486c612e9208b375b709d728b3ba212aa0a73d0e4ddf7697f0),(64,0x6c222277821a0506856696ed930cde09564706b6d202c66c66b8b80400e413474e38511665c08900005e6dc69134520cb13734221d480081f08c3d58ae71f88c3b934a91dc0128da07aa798b375b12aa0a73d0e4ddf7697f00060488bf200808),(64,0x30006bf500b0240020500006d7050054d9d06a64002e00002966b8b805001e8d900b00801500400900275705100401ba200026f703f0080018e600681205965701389c99e64876505400427c646137c6b66c05ebd600286030127c00432100e),(64,0x151dd500409f001750045e0dcf46c21e112065c08900005e6dcad5345216b13e3b2012267f21210007578ec76168b73102c68d1f068466d4a512ce2bafe12a0f60386490136ed930cde09564706b9e066966c66b8b803c20ed59011733b507cd),(64,0x2dd0427bd978195dee6466be03700401c2a60041992a20042fd11813474e38565e03bb5417901668b73102c64c03b7338c57cd02c22a7e5bde6b20378340fd7cd02c002bcf44521e68444101a6c264714b930dee04a6dc0186c21bd0106c29c1),(64,0x218d59701057b507cd030a5b6b215701668bb072200686fd03776900014f05cacf02000e0f09d924e79d66200702665e11b67803f006073dd504600072b0010342a4651662923171002087016046900640cf42a264601b14ac6ba24bd625e67d),
 (64,0x5e6dcb9d34521ab13b2c20122a7f26c14c91210580f603206201065b132e2bafe1300f60386790030066440aa002055c4900201300203f76500464106201667cb6100101501c64a050a83db564804ce1a055930647bc8bc50299d800c040),(64,0x446c31bd01429400846503879e025c7600008fa5500104b6dc0366c31e10040c01d067929400848922aa6602a6f30080da9d92207e500e836230778228050c9800f00e64804ce1a05503e64707168b0129d800c0480f213474e38512465c089),(64,0x3400627c6ae00e02a00006416a02e02802602422c68400a28e6460156d103d0001d505cacf0200162946460236d103d0001d505cacf02000e2aa64602e0e000164d01d0c006072baa82aa0084450462686fdbc514b93000008fa5500104bb6e),(64,0xb13e3b2012267f21210580f60320626449448640580f603206201065b0cc7a665c085000062b6e6a5136e2bafe134d6000667a15c0046410620586510217ee7bd01500e64804ce1a05503e64709d6690129d800c04021cd5901f733b508a1731),(64,0x5503e64709d6690129d800c040218d59701057b507cd0309000160be0860aad0cdbc6c30147410080160be0860aad0c02401226e69f8b932527e0043210106c29c113d7cf02b00409f00104be0dcf46c21e112065c08900005e6dcad5345216),(64,0x8900005e6dcb2c34521277820e7441216ed93083408d64706b6d202c66c66b8b8038d480081f08c3d58ae71f88c3b934a91dc0128da07aa790580f603206201065b132e2bafe130d6000664415c0046410620586510217ee7c8db564804ce1a),
 (64,0x7d3671325bfb174de07f087d1e10de13074e3456d62017342210580ee7756ac0528650ee7756ac0528650ee7756ac05201c65b20264905001021079d00b94e64804ce1a05503e64707168b0129d800c044a83662011733b507cd7716c211c65c),(64,0x640146a47810d806402a000da404e8bf0e013074e21c68420c6868161d205802601420a68688800608417a01606601c02e78d147c6ba2477c23e67d2dd5852040148da20407e008441018a0f0e818a00c01667130100e78d1220000e705c792),(21,0xa25ca6a25ca6a2505e00867a944864a25ca60de14875e12ad600080d806a0b0)
]
private lemma gs : (qH (List.range' 33 1) (vD zg wk uC kd kk) ⟨[],0,0,d_gs⟩).1=true:=by decide +kernel
private def d_gr : List (Nat × Nat):=[
 (64,0xce05e79201c252744262aa329400816eb47008bcf29200422123cb13194de07f0002a112012820041fd2586459531b60940100b91f06861dc0947792006841ec07c6c76a57b26c10fd63165094704a67a05f647e0f1150166d56f702dacf030),(64,0x2203003c28277c2ae00801265c05600017605802602025880866200b00c01667c73700c64005a64704ea5505004cdee0426510020540082be6461d7de16c0006b5f1bd4612848a609923068600403c07a06213c0500185c948525479d156669),(64,0xce600600c01e1580000b2dcc024284004196de000067a043d3306d00010501667802973103423e050c9803dd3306d65c0ab01668b73103c246c8a0579ae000175016909acf02424468423268629864529864529867c698851008668b5a0ac736),(64,0x2a0646163c6b66c05ebd625a67d2dd58523a68444124e67d2fd00828e6461a7de16c0006b5e1bd0752548a6099190de07f00028b920127e0041fd254ce60201b60940100b95ed1e86861d40947796a57b26c10fd6311d86862026841f268625a),(64,0x66900c7ae2f0646db002a8370500000d700012d9dfacf02c04e2a4008445286684465010c4e00803623ebd448927aa66004c4e2727e526a80812a9d926877327879d17a6690ce05e79201c276744286aa32b8008192b4703094c2b600422100c),(64,0x3f6b2157016b72c5400c02423c684228686cf903c1d2080014226080c9801f6a264c9780ff7337656d106966c01602c6d29006400480062d66ae03623ebd427c6840122d6646017727669a9d1ed90966900c6a02e4646701037669a9d1ed909),
 (64,0x6861ea6861f26861f06861f06869600067e101e1580000b2dcc024280004192de07f026864526864526867c6986d8008668b5a0ac7360220300108b927264501c0242260048762706458c802564c9780ffbd802c6d109502c84503425079d833),(64,0xbc80729a925e6ad98b6508b375b650709650bf9bf9bf9bf9bfaba2c1faf203664475794500b65e043b3c06f8a19d871603c6b3ae70b4837d0765c0e79a966d4a965370975b6509fa6509fa6509fa6539fa6539fa6539fa9fa6539fa9fa6531d8),(64,0x7f082122113cb478f3ae70b86b7bc80729a925e6ad98b650bf9bf9bf9bfabfaba2c1fc1f120a0a68dc430b665c0cd00007072b02423077a01979473378b002a4bcbf03801c6a9128bba2247780046c317ade07f082122113cb478f3ae70b86b7),(64,0xbfaa25ca695f64d64d087ca6a25ca6a25ca6653bf9709650bf9bfabfaba2c1fc1f120a0a68dc430b665c0cd00007072b02423077a01979473378b002a4bcbf03801c81b69b01173378bb3c0c90026470539a6002a0c0442247780046c317ade0),(64,0x64464d64d087ca6673798cba85d02ab6a673798cba85d02ab6a6506b8798cba85d02ab6a650a41bfabfaba2c1faf2036644055c6b66cb1804fbd8653709650bf9bfabfaba2c1faf2036644055c6b66cb1804fbd8653709650653709650bf9bfa),(64,0xcba650653673cba6b8cba6506b89036506536736b8a25ca6a25ca6c1fc1fc1fc1f64212a06201064212a06201064212a06201064212a06201064212a02a89f6b8cba85d02ab6a6736b8cba85d02ab6a650798cba85d02ab6a6506737989038e9),
 (7,0x6506736b8cba650653673)
]
private lemma gr : (qH (List.range' 34 11) (vD zg wk uC kd kk) ⟨[],0,0,d_gr⟩).1=true:=by decide +kernel
private def d_bj : List (Nat × Nat):=[
 (64,0x208a2100c06600405a114be7020210a21b933651f401274e0d4b971da6861c8c311d86866a40021ca0080847366a96be757205ab17f06d322a0146a022aa520315e960d20c01475e17abaa73466d22177e01a0366d2be99a6b6d66c028698040),(64,0x5d7d765e84f06969900f9627c500465700d0106460020540080560140b866a018050028d1db78d0b86d02b64600d008644002034d300d56400167619df690028d300d56400167619df6900281f401474e1200bc77580220867d66d365b8f008),(64,0x73379a0a9640010643981040698034d481e0649bd41f06841de6861ccc311dc68621279d009002a9e083b7f03068b73702421067d0c012407c00c2fd60d4c9b54a4e0f166b01676168b7370301f401474e1200bc77580220867d66d365000720),(64,0x1498006c16c00604289f1d868666d5edd300d56400167619df690028d300d56400167619df690028d1db78d0b86d02b64600d008644002034d481e0649bd41f06841de686002a9e16a00c0800181dc70d6be757205ab17f09750315c94c968f),(64,0x6499d66d100764865704b64700b04c64a64004e64c05178b7e302868100065106020a8c30082746ad24a67c00826c6b61e60128da084a7922687f18a76f699057000a4e0f166b01676168b7370301f401474e1200bc77580220867d66d3651c4),(64,0x64704f64c04f647059c4a65705f02e64e7c50120006460741f287800827479c2326630088212211ce01298002a23a77920e01275e130b4716e0000c6658651056a22a220000c201668103803416a0000ca6586801fc68401023a67c9a41fa8c3),
 (64,0x64900d00664864a64004e64c04f64700b04c64a64004e73301267a01902c01064600205c21aa2100826c7001fe01274e0deb9722687f18a76f651056a22a22a220000687ca0200407831e46860102226639a41e28786499d66d1003a6c04d64a),(64,0x69c04d7db045d2fe0f06100101700301764e0010170016f764606016e0000c665865415c00406605e7af16a0000ca661007d2f04d9c105365e05175a04764c065002017001017001017ce37fe651058002b7b00203201068021467d008212a21),(64,0xa4f0ac036644111b7f64001603065101c16e0000c665865415c00409a02c01e01c16a0000b601287600265079817e0da0081760000be66100565e05175a0459c105365e84f06900101764e001017001017010646002050a4f0c2661003d2f057),(2,0x650653)
]
private lemma bj : (qH (List.range' 0 45) (j8 zg wk uC) ⟨[],0,0,d_bj⟩).1=true:=by decide +kernel
theorem uZ : yYOk:=
  ⟨gP,
   allOk_range' rfl rfl (allOk_of_qH ga) (allOk_range' rfl rfl (allOk_of_qH gU) (allOk_range' rfl rfl (allOk_of_qH gS) (allOk_range' rfl rfl (allOk_of_qH gO) (allOk_of_qH gQ)))),
   allOk_of_qH bB,
   allOk_of_qH bD,
   allOk_range' rfl rfl (allOk_of_qH gq) (allOk_range' rfl rfl (allOk_of_qH gs) (allOk_of_qH gr)),
   allOk_of_qH bj⟩
end NS4

open NS1 NS4 A164736.CVec

-- Rotate the five configurations to the canonical order checked by ui,
-- following the zero-padding case of NS4.w7 in #229845.
theorem OMA.solution : OMA.R_oeis_a164736_R1.H1 := by
  unfold OMA.R_oeis_a164736_R1.H1
  dsimp only
  intro u hu h5 hall
  by_contra hne
  obtain ⟨n,c,hc,_,hz⟩ := translate u hu h5 (fun i hi => (hall i hi).1) hne
  have zero : ∀ i < 5, n - 2*qA ((qB n)^[i] c) = 0 := by
    intro i hi
    have h : ((fnNext 0)^[i] u) 0 = 0 := (hall i hi).2.1
    rw [hz i hi.le,h,mul_zero]
  let index := fun i => zK (qf ((qB n)^[i] c)) (qV ((qB n)^[i] c))
  have period : ∀ t, index (t+5) = index t := by
    intro t
    unfold index
    rw [Function.iterate_add_apply,hc.2.1]
  obtain ⟨r,_,hr⟩ := vT index period
  apply ui uZ (yl hc r)
  · intro i _
    rw [← Function.iterate_add_apply,zN hc.2.1]
    exact zero _ (Nat.mod_lt _ (by decide))
  · have rot (j : ℕ) : (qB n)^[j] ((qB n)^[r] c) = (qB n)^[r+j] c := by
      rw [Nat.add_comm r j,Function.iterate_add_apply]
    have r1 : qB n ((qB n)^[r] c) = (qB n)^[r+1] c := rot 1
    rw [r1,rot 2,rot 3,rot 4]
    exact hr
