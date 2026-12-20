import OMAStatements.S_arxiv_2511_02760
import Mathlib
open OMA.S_arxiv_2511_02760
namespace DetourProof
variable {V E : Type*} {r s : E → V} {H : Set V} {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E}
private lemma down {i j : ℕ} (hj : Within n j) (h : i ≤ j) : Within n i := fun m hm => h.trans (hj m hm)
private lemma stay (her : ∀ a, r a ∈ H → s a ∈ H) {S : Set V} (p : PathIn r s S n v e) {i j : ℕ} (hi : v i ∈ H) (hij : i ≤ j) (hj : Within n j) : v j ∈ H := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    obtain ⟨a,_,hr,hs⟩ := p.2 j hj
    rw [← hs]; apply her; rw [hr]; exact ih (down hj (by omega))
private lemma restrictD (S : Set V) (allD : HasDistinctDetours r s Set.univ) (endp : ∀ x ∈ S, (∀ a, r a = x → s a ∉ S) → ∀ a, r a ≠ x) (conv : ∀ m w f, PathIn r s Set.univ (some m) w f → w 0 ∈ S → w m ∈ S → ∀ i, Within (some m) i → w i ∈ S) : HasDistinctDetours r s S := by
  intro n v e p inj term
  obtain ⟨m,w,f,q,⟨i,hi,wi⟩,⟨j,hj,wj⟩,fresh⟩ := allD n v e ⟨fun _ _ => trivial,p.2⟩ inj (by intro m hm a ha; exact (endp _ (p.1 m (by simp [Within,hm])) (term m hm) a ha).elim)
  exact ⟨m,w,f,⟨conv m w f q (wi ▸ p.1 i hi) (wj ▸ p.1 j hj),q.2⟩,⟨i,hi,wi⟩,⟨j,hj,wj⟩,fresh⟩
private lemma tailD (D : HasDistinctDetours r s H) (p : PathIn r s Set.univ n v e) (inj : Set.InjOn v {i | Within n i}) (term : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V)) (b : ℕ) (hb : Within n b) (inside : ∀ i, Within n i → b ≤ i → v i ∈ H) (before : ∀ i, i < b → v i ∉ H) : ∃ m w f, PathIn r s Set.univ (some m) w f ∧ (∃ i, Within n i ∧ w 0 = v i) ∧ (∃ j, Within n j ∧ w m = v j) ∧ ∃ k < m, ∀ l, Within n (l+1) → f k ≠ e l := by
  let t := n.map (fun m => m-b)
  have eqv (i : ℕ) : Within t i ↔ Within n (b+i) := by
    cases n with
    | none => simp [t,Within]
    | some m => simp [Within] at hb; simp [t,Within]; omega
  obtain ⟨m,w,f,q,⟨i,hi,wi⟩,⟨j,hj,wj⟩,k,hk,hf⟩ := D t (fun i => v (b+i)) (fun i => e (b+i)) ⟨fun i h => inside _ ((eqv i).mp h) (by omega),fun i h => p.2 _ ((eqv _).mp h)⟩ (by intro i hi j hj h; have hh := inj ((eqv i).mp hi) ((eqv j).mp hj) h; omega) (by intro m hm a ha; cases n with | none => simp [t] at hm | some z => simp [t] at hm; simp [Within] at hb; exact (term z rfl a (ha.trans (congrArg v (show b+m=z by omega))) trivial).elim)
  refine ⟨m,w,f,⟨fun _ _ => trivial,q.2⟩,⟨_,(eqv _).mp hi,wi⟩,⟨_,(eqv _).mp hj,wj⟩,k,hk,?_⟩
  intro l hl he
  by_cases h : b ≤ l
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact hf d ((eqv _).mpr hl) he
  · obtain ⟨a,ha,hr,_⟩ := q.2 k (by simp [Within]; omega)
    obtain ⟨c,hc,hc',_⟩ := p.2 l hl
    have ac : a=c := Option.some.inj (ha.symm.trans (he.trans hc))
    subst c
    exact before l (by omega) (hc' ▸ hr.symm ▸ q.1 k (by simp [Within]; omega))
end DetourProof
open DetourProof
 theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  classical
  intro V E r s H her sat
  constructor
  · intro D
    constructor
    · apply restrictD H D
      · intro x hx ht a ha; exact ht a ha (her a (ha ▸ hx))
      · intro m w f q h _ i hi; exact stay her q h (Nat.zero_le _) hi
    · apply restrictD Hᶜ D
      · intro x hx ht a ha; apply hx; exact sat x ⟨a,ha⟩ (by intro c hc; by_contra hn; exact ht c hc hn)
      · intro m w f q _ h i hi hh; apply h; exact stay her q hh (hi m rfl) (by simp [Within])
  · rintro ⟨dh,dc⟩ n v e p inj term
    by_cases ex : ∃ i, Within n i ∧ v i ∈ H
    · let b := Nat.find ex
      have hb := Nat.find_spec ex
      exact tailD dh p inj term b hb.1 (fun i hi le => stay her p hb.2 le hi) (fun i lt hh => Nat.find_min ex lt ⟨down hb.1 (Nat.le_of_lt lt),hh⟩)
    · exact tailD dc p inj term 0 (by intro m _; omega) (fun i hi _ hh => ex ⟨i,hi,hh⟩) (by intro i h; omega)
