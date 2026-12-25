import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1

/-!
Proof of `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H1`.

Unrolls `N` applications of the update circuit `upd`, followed by the readout circuit `read`, into one
circuit with `2 + N * upd.1.length + read.1.length` gates. Two gates make constant `false` (wire `N`)
and `true` (wire `N + 1`). Each block embeds a circuit through `remap`: an input index goes to the wire
of the current state or table bit, a gate index goes to the new wires of the block, and an index out of
range goes to the `false` wire. `emb` shows by induction over the gates that the embedded block appends
exactly the wires the circuit computes locally, and `stp_ok` keeps the invariant `Inv` (the wires start
with the table and a `false` wire, and the state wires hold the current state) from block to block.
-/

namespace CircuitUnroll

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

private def ev (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

private def run (c : List Gate × List ℕ) (x : List Bool) : List Bool :=
  c.2.map ((ev c.1 x)[·]?.getD false)

private lemma ev_len (gs : List Gate) (x : List Bool) : (ev gs x).length = x.length + gs.length := by
  induction gs generalizing x <;> simp_all [ev] <;> omega

private lemma ev_app (a b : List Gate) (x : List Bool) : ev (a ++ b) x = ev b (ev a x) :=
  List.foldl_append

private def remap (F : ℕ) (inp : List ℕ) (off M u : ℕ) : ℕ :=
  if h : u < inp.length then inp[u] else if u < inp.length + M then off + (u - inp.length) else F

private lemma look (F M off : ℕ) (inp : List ℕ) (W s : List Bool) (hF : W[F]? = some false)
    (hb : ∀ i ∈ inp, i < W.length) (ho : W.length = off) (hs : s.length ≤ M) (u : ℕ) :
    (W ++ s)[remap F inp off M u]?.getD false = (inp.map (W[·]?.getD false) ++ s)[u]?.getD false := by
  subst ho
  unfold remap
  split_ifs with h1 h2 <;> grind

private lemma emb (F M off : ℕ) (inp : List ℕ) (W : List Bool) (hF : W[F]? = some false)
    (hb : ∀ i ∈ inp, i < W.length) (ho : W.length = off) (gs : List Gate) (s : List Bool)
    (hs : s.length + gs.length ≤ M) :
    ∃ t, ev gs (inp.map (W[·]?.getD false) ++ s) = inp.map (W[·]?.getD false) ++ t ∧
      ev (gs.map fun g => (g.1, remap F inp off M g.2.1, remap F inp off M g.2.2)) (W ++ s) = W ++ t := by
  induction gs generalizing s with
  | nil => exact ⟨s, rfl, rfl⟩
  | cons g gs ih =>
    simp only [ev, List.map_cons, List.foldl_cons, look F M off inp W s hF hb ho (by simp at hs; omega),
      List.append_assoc] at ih ⊢
    exact ih _ (by simp at hs ⊢; omega)

private def stp (N : ℕ) (e : List ℕ) (c p : List Gate × List ℕ) : List Gate × List ℕ :=
  let r := remap N (p.2 ++ e) (N + p.1.length) c.1.length
  (p.1 ++ c.1.map fun g => (g.1, r g.2.1, r g.2.2), c.2.map r)

private abbrev Inv (T : List Bool) (p : List Gate × List ℕ) (S : List Bool) : Prop :=
  (∃ t, ev p.1 T = T ++ false :: t) ∧ p.2.map ((ev p.1 T)[·]?.getD false) = S ∧
    ∀ i ∈ p.2, i < (ev p.1 T).length

private lemma stp_ok (T S : List Bool) (e : List ℕ) (c p : List Gate × List ℕ)
    (he : ∀ i ∈ e, i < T.length) (h : Inv T p S) :
    Inv T (stp T.length e c p) (run c (S ++ e.map (T[·]?.getD false))) := by
  obtain ⟨⟨t, ht⟩, rfl, h3⟩ := h
  have hF : (ev p.1 T)[T.length]? = some false := by simp [ht]
  have hb : ∀ i ∈ p.2 ++ e, i < (ev p.1 T).length := by grind
  obtain ⟨t', e1, e2⟩ := emb _ c.1.length _ _ _ hF hb (ev_len _ _) c.1 [] (by simp)
  have hl := ev_len c.1 ((p.2 ++ e).map ((ev p.1 T)[·]?.getD false))
  simp only [List.append_nil] at e1 e2
  rw [e1] at hl
  have hx : (p.2 ++ e).map ((ev p.1 T)[·]?.getD false) =
      p.2.map ((ev p.1 T)[·]?.getD false) ++ e.map (T[·]?.getD false) := by
    simp [ht]
    exact fun a ha => by rw [List.getElem?_append_left (he a ha)]
  rw [← hx]
  refine ⟨⟨t ++ t', ?_⟩, ?_, ?_⟩ <;> simp only [stp, ev_app, e2]
  · simp [ht]
  · rw [run, e1, List.map_map]
    exact List.map_congr_left fun u _ => look _ _ _ _ _ _ hF hb (ev_len _ _) (by simp at hl; omega) u
  · simp only [List.mem_map]
    rintro _ ⟨u, -, rfl⟩
    have := ev_len p.1 T
    have := congrArg List.length ht
    simp at hl this
    unfold remap
    split_ifs with h1 h2
    · exact (hb _ (List.getElem_mem h1)).trans_le (by simp)
    all_goals simp at h1 h2 ⊢; omega

private def bs (N : ℕ) (start : List Bool) (upd : List Gate × List ℕ) : ℕ → List Gate × List ℕ
  | 0 => ([(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)], start.map (N + ·.toNat))
  | k + 1 => stp N [k] upd (bs N start upd k)

private lemma bs_len (N : ℕ) (start : List Bool) (upd : List Gate × List ℕ) (k : ℕ) :
    (bs N start upd k).1.length = 2 + k * upd.1.length := by
  induction k <;> simp [bs, stp, *] <;> ring

private lemma spec (T start : List Bool) (upd : List Gate × List ℕ) (k : ℕ) (hk : k ≤ T.length) :
    Inv T (bs T.length start upd k) ((T.take k).foldl (fun s b => run upd (s ++ [b])) start) := by
  induction k with
  | zero =>
    refine ⟨⟨[true], by simp [bs, ev]⟩, ?_, by simp [bs, ev]; omega⟩
    simp [bs, ev]
    exact List.map_id'' (by simp [List.getElem?_append]) _
  | succ k ih =>
    have h := stp_ok T _ [k] upd _ (by simp; omega) (ih (by omega))
    rw [show [k].map (T[·]?.getD false) = [T[k]] by simp [show k < T.length by omega]] at h
    rwa [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

end CircuitUnroll

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro N start upd read
  refine ⟨CircuitUnroll.stp N [] read (CircuitUnroll.bs N start upd N), ?_, fun T hT => ?_⟩
  · simp [CircuitUnroll.stp, CircuitUnroll.bs_len]
  · subst hT
    obtain ⟨-, h, -⟩ := CircuitUnroll.stp_ok T _ [] read _ (by simp)
      (CircuitUnroll.spec T start upd _ le_rfl)
    simp at h
    exact h
