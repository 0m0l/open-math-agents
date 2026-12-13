import OMAStatements.S_mo_323735
import Mathlib

namespace OMA.P323735
open OMA.S_mo_323735

theorem part1 {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n) :
    Embeds p h f ↔ ∀ i, stageOK p h f i := by
  constructor
  · rintro ⟨hinj, htag, harc⟩ i
    refine ⟨htag i, fun j hj he => ?_, fun j _ key => ⟨harc j i key, harc i j key⟩⟩
    exact (ne_of_lt hj) (hinj he)
  · intro H
    refine ⟨?_, fun i => (H i).1, ?_⟩
    · intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (H b).2.1 a hlt hab
      · exact (H a).2.1 b hlt hab.symm
    · intro i j key
      rcases le_total j i with hji | hij
      · exact ((H i).2.2 j hji key).2
      · exact ((H j).2.2 i hij key).1

theorem mem_pool {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n)
    (hf : Embeds p h f) (i : Fin m) (s : Probe m k) (hs : justified p i s) :
    f i ∈ pool p h f i s := by
  simp only [pool, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hf.2.1 i, ?_⟩
  cases s with
  | tagOnly => trivial
  | loopAt key => exact lt_of_lt_of_le hs (hf.2.2 i i key)
  | fromEarlier j key => exact lt_of_lt_of_le hs.2 (hf.2.2 j i key)
  | toEarlier j key => exact lt_of_lt_of_le hs.2 (hf.2.2 i j key)

theorem mem_traces {m n d : ℕ} (pick : Picker m n d) (f : Fin m → Fin n) (z : Fin m → Fin d) :
    z ∈ traces pick f ↔ ∀ i, pick f i (z i) = some (f i) := by
  simp [traces, tickets, Fintype.mem_piFinset]

theorem traces_eq {m n d : ℕ} (pick : Picker m n d) (hc : Causal pick) (f g : Fin m → Fin n)
    (z : Fin m → Fin d) (hf : z ∈ traces pick f) (hg : z ∈ traces pick g) : f = g := by
  rw [mem_traces] at hf hg
  have key : ∀ t : ℕ, ∀ i : Fin m, i.val < t → f i = g i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      have := hc f g i (fun j hj => ih j (by
        have : j.val < i.val := hj
        omega)) (z i)
      rw [hf i, hg i] at this
      exact Option.some.inj this
  funext i
  exact key (i.val + 1) i (by omega)

end OMA.P323735

open OMA.P323735 OMA.S_mo_323735 in
theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  intro m n k d p h select pick cap hc hj huniform hcap
  have part2 : ∀ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
    intro f hf
    have hf' : Embeds p h f := by
      simpa [embeddings] using hf
    rw [traces, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    have : ∀ i, (tickets pick f i).card * (pool p h f i (select f i)).card = d := by
      intro i
      exact huniform f i (f i) (mem_pool p h f hf' i _ (hj f i))
    simp [this]
  refine ⟨part1 p h, part2, ?_, ?_⟩
  · rw [Finset.sum_congr rfl part2, Finset.sum_const, smul_eq_mul]
  · rw [Finset.card_biUnion]
    · calc (embeddings p h).card * d ^ m = ∑ f ∈ embeddings p h, d ^ m := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ f ∈ embeddings p h,
            (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) :=
          Finset.sum_congr rfl (fun f hf => (part2 f hf).symm)
        _ ≤ ∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, cap i) :=
          Finset.sum_le_sum (fun f _ => Nat.mul_le_mul_left _
            (Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => hcap f i)))
        _ = (∑ f ∈ embeddings p h, (traces pick f).card) * ∏ i, cap i :=
          (Finset.sum_mul _ _ _).symm
    · intro f _ g _ hfg
      show Disjoint (traces pick f) (traces pick g)
      rw [Finset.disjoint_left]
      intro z hzf hzg
      exact hfg (traces_eq pick hc f g z hzf hzg)
