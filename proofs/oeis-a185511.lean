import OMAStatements.S_oeis_a185511
import Mathlib
open OMA.S_oeis_a185511

private def tri (d : ℕ) := d*(d+1)/2

private lemma step (d : ℕ) : tri (d+1) = tri d + d+1 := by
  unfold tri
  have h : (d+1)*(d+1+1)=d*(d+1)+2*(d+1) := by ring
  rw [h]; omega

private lemma cell (n k : ℕ) : T (n+1) (k+1) = tri (n+k)+n+1 := by
  unfold T tri
  have h : n+1+(k+1)-1=n+k+1 := by omega
  have g : n+1+(k+1)-2=n+k := by omega
  rw [h,g,Nat.mul_comm]; omega

private lemma cover (i : ℕ) : ∃ n k, T (n+1) (k+1)=i+1 := by
  induction i with
  | zero => exact ⟨0,0,rfl⟩
  | succ i ih =>
    obtain ⟨n,k,h⟩ := ih
    rw [cell] at h
    cases k with
    | zero => exact ⟨0,n+1,by simp [cell,step] at *; omega⟩
    | succ k => exact ⟨n+1,k,by rw [cell,show n+1+k=n+(k+1) by omega]; omega⟩

private lemma uniqueCell {n k m l : ℕ} (h : T (n+1) (k+1)=T (m+1) (l+1)) : n=m ∧ k=l := by
  rw [cell,cell] at h
  have mono : Monotone tri := monotone_nat_of_le_succ fun d => by rw [step]; omega
  have sep (a b c d : ℕ) (lt : a+b<c+d) : tri (a+b)+a+1 < tri (c+d)+c+1 := by
    have := mono (show a+b+1 ≤ c+d by omega); rw [step] at this; omega
  rcases lt_trichotomy (n+k) (m+l) with lt|eq|gt
  · have := sep _ _ _ _ lt; omega
  · rw [eq] at h; omega
  · have := sep _ _ _ _ gt; omega

private lemma infS (H : A185510Conjecture) (n : ℕ) : (S (n+1)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k,hk,hb⟩ := (H (n+1) (by omega)).exists_gt (prime (b+1)+1)
  obtain ⟨kp,hp⟩ := hk
  obtain ⟨j,hj⟩ : T (n+1) k ∈ Set.range (Nat.nth Nat.Prime) := by rw [Nat.range_nth_of_infinite Nat.infinite_setOf_prime]; exact hp
  refine ⟨j+1,⟨by omega,k,kp,hj.symm⟩,?_⟩
  by_contra! bad
  have le := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (show j ≤ b by omega)
  change Nat.nth Nat.Prime b + 1 < k at hb
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [hj,cell] at le
  have low : ∀ d, d ≤ tri d := by intro d; induction d with | zero => decide | succ d ih => rw [step]; omega
  change tri (n+q)+n+1 ≤ Nat.nth Nat.Prime b at le
  have := low (n+q); omega

theorem OMA.solution : type_of% @OMA.S_oeis_a185511.main := by
  intro H a ha
  classical
  have memU (n k : ℕ) : U (n+1) (k+1) ∈ S (n+1) := Nat.nth_mem_of_infinite (infS H n) k
  constructor
  · rintro (_|i) hi; · contradiction
    obtain ⟨n,k,h⟩ := cover i
    rw [← h,ha _ _ (by omega) (by omega)]; exact (memU n k).1
  constructor
  · rintro (_|i) hi (_|j) hj eq <;> try contradiction
    obtain ⟨n,k,h⟩ := cover i
    obtain ⟨m,l,g⟩ := cover j
    rw [← h,← g,ha _ _ (by omega) (by omega),ha _ _ (by omega) (by omega)] at eq
    obtain ⟨x,hx,ex⟩ := (memU n k).2
    obtain ⟨y,hy,ey⟩ := (memU m l).2
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
    rw [eq] at ex
    obtain ⟨rfl,rfl⟩ := uniqueCell (ex.trans ey.symm)
    have := (Nat.nth_strictMono (infS H n)).injective eq
    simp_all [U]
  · rintro m hm
    have pm := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (m-1)
    have pos : 0 < prime m := pm.pos
    obtain ⟨n,k,h⟩ := cover (prime m-1)
    have hs : m ∈ S (n+1) := ⟨hm,k+1,by omega,by omega⟩
    obtain ⟨l,hl⟩ : m ∈ Set.range (Nat.nth (fun z => z ∈ S (n+1))) := by
      have e : Set.range (Nat.nth (fun z => z ∈ S (n+1))) = S (n+1) := Nat.range_nth_of_infinite (infS H n)
      rw [e]; exact hs
    exact ⟨T (n+1) (l+1),by simp [cell],by rw [ha _ _ (by omega) (by omega)]; exact hl⟩
