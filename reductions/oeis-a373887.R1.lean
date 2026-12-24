import OMAStatements.S_oeis_a373887

/-!
Credit: @kimihiro64
Finite certificate for three-term semiprime progressions ending in eligible
semiprimes at most 1024. The supplied differences are checked against the
standard prime-factor lists of both preceding terms.
-/

namespace OMA.R_oeis_a373887_R1

open OMA.S_oeis_a373887 (isSemiprime semiprimeRank)

private theorem semi_iff {s : ℕ} : isSemiprime s ↔ s.primeFactorsList.length = 2 := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq
    simpa [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] using h
  · intro h
    obtain ⟨p,q,hl⟩ : ∃ p q : ℕ, s.primeFactorsList = [p,q] := by
      cases hs : s.primeFactorsList with
      | nil => simp [hs] at h
      | cons p ps =>
        cases ps with
        | nil => simp [hs] at h
        | cons q qs =>
          have hnil : qs = [] := by simpa [hs] using h
          subst qs
          exact ⟨p,q,rfl⟩
    have hp : p ∈ s.primeFactorsList := by simp [hl]
    have hq : q ∈ s.primeFactorsList := by simp [hl]
    have hn : s ≠ 0 := by
      intro hz
      subst s
      simpa using h
    exact ⟨p, q, Nat.prime_of_mem_primeFactorsList hp, Nat.prime_of_mem_primeFactorsList hq,
      by simpa [hl] using (Nat.prod_primeFactorsList hn).symm⟩

private def factorTable : Array (Array (List ℕ)) := #[
  #[[], [], [2], [3], [2,2], [5], [2,3], [7], [2,2,2], [3,3], [2,5], [11], [2,2,3], [13], [2,7], [3,5], [2,2,2,2], [17], [2,3,3], [19], [2,2,5], [3,7], [2,11], [23], [2,2,2,3], [5,5], [2,13], [3,3,3], [2,2,7], [29], [2,3,5], [31]],
  #[[2,2,2,2,2], [3,11], [2,17], [5,7], [2,2,3,3], [37], [2,19], [3,13], [2,2,2,5], [41], [2,3,7], [43], [2,2,11], [3,3,5], [2,23], [47], [2,2,2,2,3], [7,7], [2,5,5], [3,17], [2,2,13], [53], [2,3,3,3], [5,11], [2,2,2,7], [3,19], [2,29], [59], [2,2,3,5], [61], [2,31], [3,3,7]],
  #[[2,2,2,2,2,2], [5,13], [2,3,11], [67], [2,2,17], [3,23], [2,5,7], [71], [2,2,2,3,3], [73], [2,37], [3,5,5], [2,2,19], [7,11], [2,3,13], [79], [2,2,2,2,5], [3,3,3,3], [2,41], [83], [2,2,3,7], [5,17], [2,43], [3,29], [2,2,2,11], [89], [2,3,3,5], [7,13], [2,2,23], [3,31], [2,47], [5,19]],
  #[[2,2,2,2,2,3], [97], [2,7,7], [3,3,11], [2,2,5,5], [101], [2,3,17], [103], [2,2,2,13], [3,5,7], [2,53], [107], [2,2,3,3,3], [109], [2,5,11], [3,37], [2,2,2,2,7], [113], [2,3,19], [5,23], [2,2,29], [3,3,13], [2,59], [7,17], [2,2,2,3,5], [11,11], [2,61], [3,41], [2,2,31], [5,5,5], [2,3,3,7], [127]],
  #[[2,2,2,2,2,2,2], [3,43], [2,5,13], [131], [2,2,3,11], [7,19], [2,67], [3,3,3,5], [2,2,2,17], [137], [2,3,23], [139], [2,2,5,7], [3,47], [2,71], [11,13], [2,2,2,2,3,3], [5,29], [2,73], [3,7,7], [2,2,37], [149], [2,3,5,5], [151], [2,2,2,19], [3,3,17], [2,7,11], [5,31], [2,2,3,13], [157], [2,79], [3,53]],
  #[[2,2,2,2,2,5], [7,23], [2,3,3,3,3], [163], [2,2,41], [3,5,11], [2,83], [167], [2,2,2,3,7], [13,13], [2,5,17], [3,3,19], [2,2,43], [173], [2,3,29], [5,5,7], [2,2,2,2,11], [3,59], [2,89], [179], [2,2,3,3,5], [181], [2,7,13], [3,61], [2,2,2,23], [5,37], [2,3,31], [11,17], [2,2,47], [3,3,3,7], [2,5,19], [191]],
  #[[2,2,2,2,2,2,3], [193], [2,97], [3,5,13], [2,2,7,7], [197], [2,3,3,11], [199], [2,2,2,5,5], [3,67], [2,101], [7,29], [2,2,3,17], [5,41], [2,103], [3,3,23], [2,2,2,2,13], [11,19], [2,3,5,7], [211], [2,2,53], [3,71], [2,107], [5,43], [2,2,2,3,3,3], [7,31], [2,109], [3,73], [2,2,5,11], [13,17], [2,3,37], [223]],
  #[[2,2,2,2,2,7], [3,3,5,5], [2,113], [227], [2,2,3,19], [229], [2,5,23], [3,7,11], [2,2,2,29], [233], [2,3,3,13], [5,47], [2,2,59], [3,79], [2,7,17], [239], [2,2,2,2,3,5], [241], [2,11,11], [3,3,3,3,3], [2,2,61], [5,7,7], [2,3,41], [13,19], [2,2,2,31], [3,83], [2,5,5,5], [251], [2,2,3,3,7], [11,23], [2,127], [3,5,17]],
  #[[2,2,2,2,2,2,2,2], [257], [2,3,43], [7,37], [2,2,5,13], [3,3,29], [2,131], [263], [2,2,2,3,11], [5,53], [2,7,19], [3,89], [2,2,67], [269], [2,3,3,3,5], [271], [2,2,2,2,17], [3,7,13], [2,137], [5,5,11], [2,2,3,23], [277], [2,139], [3,3,31], [2,2,2,5,7], [281], [2,3,47], [283], [2,2,71], [3,5,19], [2,11,13], [7,41]],
  #[[2,2,2,2,2,3,3], [17,17], [2,5,29], [3,97], [2,2,73], [293], [2,3,7,7], [5,59], [2,2,2,37], [3,3,3,11], [2,149], [13,23], [2,2,3,5,5], [7,43], [2,151], [3,101], [2,2,2,2,19], [5,61], [2,3,3,17], [307], [2,2,7,11], [3,103], [2,5,31], [311], [2,2,2,3,13], [313], [2,157], [3,3,5,7], [2,2,79], [317], [2,3,53], [11,29]],
  #[[2,2,2,2,2,2,5], [3,107], [2,7,23], [17,19], [2,2,3,3,3,3], [5,5,13], [2,163], [3,109], [2,2,2,41], [7,47], [2,3,5,11], [331], [2,2,83], [3,3,37], [2,167], [5,67], [2,2,2,2,3,7], [337], [2,13,13], [3,113], [2,2,5,17], [11,31], [2,3,3,19], [7,7,7], [2,2,2,43], [3,5,23], [2,173], [347], [2,2,3,29], [349], [2,5,5,7], [3,3,3,13]],
  #[[2,2,2,2,2,11], [353], [2,3,59], [5,71], [2,2,89], [3,7,17], [2,179], [359], [2,2,2,3,3,5], [19,19], [2,181], [3,11,11], [2,2,7,13], [5,73], [2,3,61], [367], [2,2,2,2,23], [3,3,41], [2,5,37], [7,53], [2,2,3,31], [373], [2,11,17], [3,5,5,5], [2,2,2,47], [13,29], [2,3,3,3,7], [379], [2,2,5,19], [3,127], [2,191], [383]],
  #[[2,2,2,2,2,2,2,3], [5,7,11], [2,193], [3,3,43], [2,2,97], [389], [2,3,5,13], [17,23], [2,2,2,7,7], [3,131], [2,197], [5,79], [2,2,3,3,11], [397], [2,199], [3,7,19], [2,2,2,2,5,5], [401], [2,3,67], [13,31], [2,2,101], [3,3,3,3,5], [2,7,29], [11,37], [2,2,2,3,17], [409], [2,5,41], [3,137], [2,2,103], [7,59], [2,3,3,23], [5,83]],
  #[[2,2,2,2,2,13], [3,139], [2,11,19], [419], [2,2,3,5,7], [421], [2,211], [3,3,47], [2,2,2,53], [5,5,17], [2,3,71], [7,61], [2,2,107], [3,11,13], [2,5,43], [431], [2,2,2,2,3,3,3], [433], [2,7,31], [3,5,29], [2,2,109], [19,23], [2,3,73], [439], [2,2,2,5,11], [3,3,7,7], [2,13,17], [443], [2,2,3,37], [5,89], [2,223], [3,149]],
  #[[2,2,2,2,2,2,7], [449], [2,3,3,5,5], [11,41], [2,2,113], [3,151], [2,227], [5,7,13], [2,2,2,3,19], [457], [2,229], [3,3,3,17], [2,2,5,23], [461], [2,3,7,11], [463], [2,2,2,2,29], [3,5,31], [2,233], [467], [2,2,3,3,13], [7,67], [2,5,47], [3,157], [2,2,2,59], [11,43], [2,3,79], [5,5,19], [2,2,7,17], [3,3,53], [2,239], [479]],
  #[[2,2,2,2,2,3,5], [13,37], [2,241], [3,7,23], [2,2,11,11], [5,97], [2,3,3,3,3,3], [487], [2,2,2,61], [3,163], [2,5,7,7], [491], [2,2,3,41], [17,29], [2,13,19], [3,3,5,11], [2,2,2,2,31], [7,71], [2,3,83], [499], [2,2,5,5,5], [3,167], [2,251], [503], [2,2,2,3,3,7], [5,101], [2,11,23], [3,13,13], [2,2,127], [509], [2,3,5,17], [7,73]],
  #[[2,2,2,2,2,2,2,2,2], [3,3,3,19], [2,257], [5,103], [2,2,3,43], [11,47], [2,7,37], [3,173], [2,2,2,5,13], [521], [2,3,3,29], [523], [2,2,131], [3,5,5,7], [2,263], [17,31], [2,2,2,2,3,11], [23,23], [2,5,53], [3,3,59], [2,2,7,19], [13,41], [2,3,89], [5,107], [2,2,2,67], [3,179], [2,269], [7,7,11], [2,2,3,3,3,5], [541], [2,271], [3,181]],
  #[[2,2,2,2,2,17], [5,109], [2,3,7,13], [547], [2,2,137], [3,3,61], [2,5,5,11], [19,29], [2,2,2,3,23], [7,79], [2,277], [3,5,37], [2,2,139], [557], [2,3,3,31], [13,43], [2,2,2,2,5,7], [3,11,17], [2,281], [563], [2,2,3,47], [5,113], [2,283], [3,3,3,3,7], [2,2,2,71], [569], [2,3,5,19], [571], [2,2,11,13], [3,191], [2,7,41], [5,5,23]],
  #[[2,2,2,2,2,2,3,3], [577], [2,17,17], [3,193], [2,2,5,29], [7,83], [2,3,97], [11,53], [2,2,2,73], [3,3,5,13], [2,293], [587], [2,2,3,7,7], [19,31], [2,5,59], [3,197], [2,2,2,2,37], [593], [2,3,3,3,11], [5,7,17], [2,2,149], [3,199], [2,13,23], [599], [2,2,2,3,5,5], [601], [2,7,43], [3,3,67], [2,2,151], [5,11,11], [2,3,101], [607]],
  #[[2,2,2,2,2,19], [3,7,29], [2,5,61], [13,47], [2,2,3,3,17], [613], [2,307], [3,5,41], [2,2,2,7,11], [617], [2,3,103], [619], [2,2,5,31], [3,3,3,23], [2,311], [7,89], [2,2,2,2,3,13], [5,5,5,5], [2,313], [3,11,19], [2,2,157], [17,37], [2,3,3,5,7], [631], [2,2,2,79], [3,211], [2,317], [5,127], [2,2,3,53], [7,7,13], [2,11,29], [3,3,71]],
  #[[2,2,2,2,2,2,2,5], [641], [2,3,107], [643], [2,2,7,23], [3,5,43], [2,17,19], [647], [2,2,2,3,3,3,3], [11,59], [2,5,5,13], [3,7,31], [2,2,163], [653], [2,3,109], [5,131], [2,2,2,2,41], [3,3,73], [2,7,47], [659], [2,2,3,5,11], [661], [2,331], [3,13,17], [2,2,2,83], [5,7,19], [2,3,3,37], [23,29], [2,2,167], [3,223], [2,5,67], [11,61]],
  #[[2,2,2,2,2,3,7], [673], [2,337], [3,3,3,5,5], [2,2,13,13], [677], [2,3,113], [7,97], [2,2,2,5,17], [3,227], [2,11,31], [683], [2,2,3,3,19], [5,137], [2,7,7,7], [3,229], [2,2,2,2,43], [13,53], [2,3,5,23], [691], [2,2,173], [3,3,7,11], [2,347], [5,139], [2,2,2,3,29], [17,41], [2,349], [3,233], [2,2,5,5,7], [701], [2,3,3,3,13], [19,37]],
  #[[2,2,2,2,2,2,11], [3,5,47], [2,353], [7,101], [2,2,3,59], [709], [2,5,71], [3,3,79], [2,2,2,89], [23,31], [2,3,7,17], [5,11,13], [2,2,179], [3,239], [2,359], [719], [2,2,2,2,3,3,5], [7,103], [2,19,19], [3,241], [2,2,181], [5,5,29], [2,3,11,11], [727], [2,2,2,7,13], [3,3,3,3,3,3], [2,5,73], [17,43], [2,2,3,61], [733], [2,367], [3,5,7,7]],
  #[[2,2,2,2,2,23], [11,67], [2,3,3,41], [739], [2,2,5,37], [3,13,19], [2,7,53], [743], [2,2,2,3,31], [5,149], [2,373], [3,3,83], [2,2,11,17], [7,107], [2,3,5,5,5], [751], [2,2,2,2,47], [3,251], [2,13,29], [5,151], [2,2,3,3,3,7], [757], [2,379], [3,11,23], [2,2,2,5,19], [761], [2,3,127], [7,109], [2,2,191], [3,3,5,17], [2,383], [13,59]],
  #[[2,2,2,2,2,2,2,2,3], [769], [2,5,7,11], [3,257], [2,2,193], [773], [2,3,3,43], [5,5,31], [2,2,2,97], [3,7,37], [2,389], [19,41], [2,2,3,5,13], [11,71], [2,17,23], [3,3,3,29], [2,2,2,2,7,7], [5,157], [2,3,131], [787], [2,2,197], [3,263], [2,5,79], [7,113], [2,2,2,3,3,11], [13,61], [2,397], [3,5,53], [2,2,199], [797], [2,3,7,19], [17,47]],
  #[[2,2,2,2,2,5,5], [3,3,89], [2,401], [11,73], [2,2,3,67], [5,7,23], [2,13,31], [3,269], [2,2,2,101], [809], [2,3,3,3,3,5], [811], [2,2,7,29], [3,271], [2,11,37], [5,163], [2,2,2,2,3,17], [19,43], [2,409], [3,3,7,13], [2,2,5,41], [821], [2,3,137], [823], [2,2,2,103], [3,5,5,11], [2,7,59], [827], [2,2,3,3,23], [829], [2,5,83], [3,277]],
  #[[2,2,2,2,2,2,13], [7,7,17], [2,3,139], [5,167], [2,2,11,19], [3,3,3,31], [2,419], [839], [2,2,2,3,5,7], [29,29], [2,421], [3,281], [2,2,211], [5,13,13], [2,3,3,47], [7,11,11], [2,2,2,2,53], [3,283], [2,5,5,17], [23,37], [2,2,3,71], [853], [2,7,61], [3,3,5,19], [2,2,2,107], [857], [2,3,11,13], [859], [2,2,5,43], [3,7,41], [2,431], [863]],
  #[[2,2,2,2,2,3,3,3], [5,173], [2,433], [3,17,17], [2,2,7,31], [11,79], [2,3,5,29], [13,67], [2,2,2,109], [3,3,97], [2,19,23], [5,5,5,7], [2,2,3,73], [877], [2,439], [3,293], [2,2,2,2,5,11], [881], [2,3,3,7,7], [883], [2,2,13,17], [3,5,59], [2,443], [887], [2,2,2,3,37], [7,127], [2,5,89], [3,3,3,3,11], [2,2,223], [19,47], [2,3,149], [5,179]],
  #[[2,2,2,2,2,2,2,7], [3,13,23], [2,449], [29,31], [2,2,3,3,5,5], [17,53], [2,11,41], [3,7,43], [2,2,2,113], [5,181], [2,3,151], [907], [2,2,227], [3,3,101], [2,5,7,13], [911], [2,2,2,2,3,19], [11,83], [2,457], [3,5,61], [2,2,229], [7,131], [2,3,3,3,17], [919], [2,2,2,5,23], [3,307], [2,461], [13,71], [2,2,3,7,11], [5,5,37], [2,463], [3,3,103]],
  #[[2,2,2,2,2,29], [929], [2,3,5,31], [7,7,19], [2,2,233], [3,311], [2,467], [5,11,17], [2,2,2,3,3,13], [937], [2,7,67], [3,313], [2,2,5,47], [941], [2,3,157], [23,41], [2,2,2,2,59], [3,3,3,5,7], [2,11,43], [947], [2,2,3,79], [13,73], [2,5,5,19], [3,317], [2,2,2,7,17], [953], [2,3,3,53], [5,191], [2,2,239], [3,11,29], [2,479], [7,137]],
  #[[2,2,2,2,2,2,3,5], [31,31], [2,13,37], [3,3,107], [2,2,241], [5,193], [2,3,7,23], [967], [2,2,2,11,11], [3,17,19], [2,5,97], [971], [2,2,3,3,3,3,3], [7,139], [2,487], [3,5,5,13], [2,2,2,2,61], [977], [2,3,163], [11,89], [2,2,5,7,7], [3,3,109], [2,491], [983], [2,2,2,3,41], [5,197], [2,17,29], [3,7,47], [2,2,13,19], [23,43], [2,3,3,5,11], [991]],
  #[[2,2,2,2,2,31], [3,331], [2,7,71], [5,199], [2,2,3,83], [997], [2,499], [3,3,3,37], [2,2,2,5,5,5], [7,11,13], [2,3,167], [17,59], [2,2,251], [3,5,67], [2,503], [19,53], [2,2,2,2,3,3,7], [1009], [2,5,101], [3,337], [2,2,11,23], [1013], [2,3,13,13], [5,7,29], [2,2,2,127], [3,3,113], [2,509], [1019], [2,2,3,5,17], [1021], [2,7,73], [3,11,31]],
  #[[2,2,2,2,2,2,2,2,2,2], [5,5,41], [2,3,3,3,19], [13,79], [2,2,257], [3,7,7,7], [2,5,103], [1031], [2,2,2,3,43], [1033], [2,11,47], [3,3,5,23], [2,2,7,37], [17,61], [2,3,173], [1039], [2,2,2,2,5,13], [3,347], [2,521], [7,149], [2,2,3,3,29], [5,11,19], [2,523], [3,349], [2,2,2,131], [1049], [2,3,5,5,7], [1051], [2,2,263], [3,3,3,3,13], [2,17,31], [5,211]]]

private def factorsAt (s : ℕ) : List ℕ :=
  ((factorTable[s/32]?).getD #[])[s%32]?.getD []

private def Cert (s : ℕ) : Prop :=
  s = 0 ∨ (factorsAt s).prod = s ∧ (factorsAt s).all (fun p => decide p.Prime) = true

private instance (s : ℕ) : Decidable (Cert s) := by unfold Cert; infer_instance

set_option maxRecDepth 4096 in
private theorem fblock0 : ∀ j : Fin 32, Cert (0+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock1 : ∀ j : Fin 32, Cert (32+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock2 : ∀ j : Fin 32, Cert (64+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock3 : ∀ j : Fin 32, Cert (96+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock4 : ∀ j : Fin 32, Cert (128+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock5 : ∀ j : Fin 32, Cert (160+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock6 : ∀ j : Fin 32, Cert (192+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock7 : ∀ j : Fin 32, Cert (224+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock8 : ∀ j : Fin 32, Cert (256+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock9 : ∀ j : Fin 32, Cert (288+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock10 : ∀ j : Fin 32, Cert (320+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock11 : ∀ j : Fin 32, Cert (352+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock12 : ∀ j : Fin 32, Cert (384+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock13 : ∀ j : Fin 32, Cert (416+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock14 : ∀ j : Fin 32, Cert (448+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock15 : ∀ j : Fin 32, Cert (480+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock16 : ∀ j : Fin 32, Cert (512+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock17 : ∀ j : Fin 32, Cert (544+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock18 : ∀ j : Fin 32, Cert (576+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock19 : ∀ j : Fin 32, Cert (608+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock20 : ∀ j : Fin 32, Cert (640+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock21 : ∀ j : Fin 32, Cert (672+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock22 : ∀ j : Fin 32, Cert (704+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock23 : ∀ j : Fin 32, Cert (736+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock24 : ∀ j : Fin 32, Cert (768+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock25 : ∀ j : Fin 32, Cert (800+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock26 : ∀ j : Fin 32, Cert (832+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock27 : ∀ j : Fin 32, Cert (864+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock28 : ∀ j : Fin 32, Cert (896+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock29 : ∀ j : Fin 32, Cert (928+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock30 : ∀ j : Fin 32, Cert (960+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock31 : ∀ j : Fin 32, Cert (992+j.val) := by decide

set_option maxRecDepth 4096 in
private theorem fblock32 : ∀ j : Fin 32, Cert (1024+j.val) := by decide

private theorem factor_cover (s : ℕ) (hhi : s ≤ 1055) : Cert s := by
  let r : Fin 32 := ⟨s % 32, Nat.mod_lt _ (by decide)⟩
  have he : s = 32*(s/32) + r.val := by dsimp [r]; omega
  have hb : s/32 ≤ 32 := by omega
  rw [he]
  generalize hq : s/32 = q at hb ⊢
  interval_cases q
  · exact fblock0 r
  · exact fblock1 r
  · exact fblock2 r
  · exact fblock3 r
  · exact fblock4 r
  · exact fblock5 r
  · exact fblock6 r
  · exact fblock7 r
  · exact fblock8 r
  · exact fblock9 r
  · exact fblock10 r
  · exact fblock11 r
  · exact fblock12 r
  · exact fblock13 r
  · exact fblock14 r
  · exact fblock15 r
  · exact fblock16 r
  · exact fblock17 r
  · exact fblock18 r
  · exact fblock19 r
  · exact fblock20 r
  · exact fblock21 r
  · exact fblock22 r
  · exact fblock23 r
  · exact fblock24 r
  · exact fblock25 r
  · exact fblock26 r
  · exact fblock27 r
  · exact fblock28 r
  · exact fblock29 r
  · exact fblock30 r
  · exact fblock31 r
  · exact fblock32 r

private theorem semi_cert {s : ℕ} (hs : 0 < s) (hhi : s ≤ 1055) :
    isSemiprime s ↔ (factorsAt s).length = 2 := by
  have ⟨hp, ha⟩ := (factor_cover s hhi).resolve_left (by omega)
  have hl : (factorsAt s).length = s.primeFactorsList.length :=
    (Nat.primeFactorsList_unique hp (fun p h =>
      of_decide_eq_true (List.all_eq_true.mp ha p h))).length_eq
  exact semi_iff.trans (by rw [hl])

private def rankFast45 : ℕ :=
  ((Finset.Icc 1 45).filter (fun m => (factorsAt m).length = 2)).card

private theorem rank_mono {a b : ℕ} (h : a ≤ b) : semiprimeRank a ≤ semiprimeRank b := by
  classical
  unfold semiprimeRank
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

set_option maxRecDepth 4096 in
private theorem rank_cut : semiprimeRank 45 = 15 := by
  classical
  have h : semiprimeRank 45 = rankFast45 := by
    unfold semiprimeRank rankFast45
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (semi_cert (by omega) (by omega)).mp h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (semi_cert (by omega) (by omega)).mpr h⟩
  rw [h]
  decide

private def table : Array (Array ℕ) := #[
  #[12, 0, 0, 14, 0, 13, 0, 0, 0, 17, 0, 11, 12, 0, 0, 0, 24, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 35, 0, 0, 19],
  #[0, 0, 0, 0, 24, 0, 0, 8, 12, 1, 0, 0, 0, 17, 0, 8, 36, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0],
  #[0, 17, 0, 0, 0, 29, 0, 0, 12, 4, 0, 3, 48, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 48, 0, 0, 0, 0, 0, 0, 23],
  #[24, 1, 0, 2, 12, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 12, 13, 0, 3, 0, 0, 0, 0, 24, 0, 0, 14, 0, 0, 0, 0],
  #[0, 0, 0, 8, 36, 0, 0, 0, 0, 14, 0, 8, 0, 2, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 7, 60, 1, 0, 2],
  #[60, 0, 0, 3, 0, 0, 0, 4, 36, 1, 0, 2, 12, 1, 0, 2, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 11],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 14, 0, 0, 0, 16, 48, 0, 0, 0, 0, 5, 0, 0, 48, 0, 0, 3, 0, 32, 0, 0],
  #[0, 0, 0, 0, 48, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 11, 0, 2, 0, 0, 0, 4, 0, 0, 36, 4, 0, 3],
  #[24, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 60, 0, 0, 0, 0, 5, 0, 16, 0, 2, 0, 0, 12, 4, 0, 3, 0, 0, 0, 0],
  #[36, 6, 0, 0, 0, 5, 0, 6, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 12, 0, 0, 3, 84, 0, 0, 19],
  #[0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 6, 0, 0, 0, 10, 24, 0, 0, 0, 84, 0, 0, 0, 0, 5, 0, 11, 48, 1, 0, 0],
  #[36, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 4, 0, 10, 0, 2, 0, 2, 0, 0, 0, 0, 60, 0, 0, 0, 0, 5, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 32, 24, 1, 0, 0, 0, 24, 0, 8, 60, 0, 0, 0, 36, 0, 0, 0],
  #[0, 0, 0, 0, 84, 0, 0, 11, 0, 13, 0, 2, 0, 0, 0, 0, 12, 0, 0, 15, 60, 0, 0, 7, 0, 0, 0, 4, 0, 0, 0, 4],
  #[0, 0, 0, 4, 0, 0, 0, 4, 24, 0, 0, 4, 0, 0, 0, 0, 0, 9, 0, 0, 60, 13, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0],
  #[12, 8, 0, 12, 0, 0, 0, 7, 0, 8, 0, 2, 12, 0, 0, 0, 60, 5, 0, 8, 0, 0, 0, 0, 0, 8, 0, 8, 96, 0, 0, 0],
  #[0, 8, 0, 0, 24, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 8, 0, 2, 0, 0, 24, 0, 0, 3],
  #[0, 5, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0],
  #[60, 32, 0, 0, 72, 0, 0, 3, 0, 0, 0, 11, 48, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0],
  #[0, 22, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 38, 0, 7, 0, 2, 0, 0, 60, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 18],
  #[0, 8, 0, 2, 0, 0, 0, 0, 108, 8, 0, 8, 36, 1, 0, 0, 0, 4, 0, 0, 72, 4, 0, 0, 0, 0, 0, 7, 0, 0, 0, 10],
  #[12, 0, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 36, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 132, 0, 0, 18],
  #[0, 0, 0, 4, 0, 9, 0, 0, 12, 0, 0, 0, 0, 5, 0, 0, 72, 9, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 72, 8, 0, 14],
  #[0, 0, 0, 7, 0, 0, 0, 4, 0, 6, 0, 2, 48, 0, 0, 0, 0, 5, 0, 0, 84, 9, 0, 0, 0, 4, 0, 0, 0, 0, 0, 10],
  #[0, 8, 0, 2, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 18, 0, 0, 36, 0, 0, 3, 24, 1, 0, 0],
  #[0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 24, 24, 0, 0, 26, 0, 20, 0, 0, 0, 0, 0, 0],
  #[60, 14, 0, 0, 0, 0, 0, 0, 24, 0, 0, 10, 0, 0, 0, 7, 0, 26, 0, 0, 60, 10, 0, 3, 0, 0, 0, 6, 0, 0, 0, 0],
  #[0, 0, 0, 12, 36, 0, 0, 12, 0, 0, 0, 4, 60, 1, 0, 0, 84, 0, 0, 0, 0, 0, 0, 10, 36, 0, 0, 0, 0, 13, 0, 0],
  #[0, 10, 0, 0, 0, 0, 0, 16, 0, 17, 0, 0, 0, 6, 0, 0, 36, 4, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12],
  #[48, 0, 0, 0, 0, 14, 0, 0, 24, 0, 0, 3, 0, 0, 0, 15, 0, 0, 0, 4, 0, 22, 0, 0, 120, 0, 0, 0, 0, 5, 0, 0],
  #[24, 9, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26]]

private def jumpAt (s : ℕ) : ℕ :=
  ((table[(s-46)/32]?).getD #[])[(s-46)%32]?.getD 0

private def Good (s : ℕ) : Prop :=
  (factorsAt s).length = 2 →
  let d := jumpAt s
  0 < d ∧ 2*d < s ∧ (factorsAt (s-2*d)).length = 2 ∧
    (factorsAt (s-d)).length = 2

private instance (s : ℕ) : Decidable (Good s) := by
  unfold Good
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block0 : ∀ i : Fin 32, Good (46+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block1 : ∀ i : Fin 32, Good (78+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block2 : ∀ i : Fin 32, Good (110+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block3 : ∀ i : Fin 32, Good (142+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block4 : ∀ i : Fin 32, Good (174+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block5 : ∀ i : Fin 32, Good (206+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block6 : ∀ i : Fin 32, Good (238+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block7 : ∀ i : Fin 32, Good (270+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block8 : ∀ i : Fin 32, Good (302+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block9 : ∀ i : Fin 32, Good (334+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block10 : ∀ i : Fin 32, Good (366+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block11 : ∀ i : Fin 32, Good (398+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block12 : ∀ i : Fin 32, Good (430+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block13 : ∀ i : Fin 32, Good (462+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block14 : ∀ i : Fin 32, Good (494+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block15 : ∀ i : Fin 32, Good (526+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block16 : ∀ i : Fin 32, Good (558+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block17 : ∀ i : Fin 32, Good (590+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block18 : ∀ i : Fin 32, Good (622+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block19 : ∀ i : Fin 32, Good (654+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block20 : ∀ i : Fin 32, Good (686+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block21 : ∀ i : Fin 32, Good (718+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block22 : ∀ i : Fin 32, Good (750+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block23 : ∀ i : Fin 32, Good (782+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block24 : ∀ i : Fin 32, Good (814+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block25 : ∀ i : Fin 32, Good (846+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block26 : ∀ i : Fin 32, Good (878+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block27 : ∀ i : Fin 32, Good (910+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block28 : ∀ i : Fin 32, Good (942+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block29 : ∀ i : Fin 32, Good (974+i.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block30 : ∀ i : Fin 32, Good (1006+i.val) := by decide

private theorem cover (s : ℕ) (hlo : 46 ≤ s) (hhi : s ≤ 1024) : Good s := by
  let r : Fin 32 := ⟨(s-46)%32, Nat.mod_lt _ (by decide)⟩
  have he : s = 46 + 32*((s-46)/32) + r.val := by dsimp [r]; omega
  have hb : (s-46)/32 ≤ 30 := by omega
  rw [he]
  generalize hq : (s-46)/32 = q at hb ⊢
  interval_cases q
  · exact block0 r
  · exact block1 r
  · exact block2 r
  · exact block3 r
  · exact block4 r
  · exact block5 r
  · exact block6 r
  · exact block7 r
  · exact block8 r
  · exact block9 r
  · exact block10 r
  · exact block11 r
  · exact block12 r
  · exact block13 r
  · exact block14 r
  · exact block15 r
  · exact block16 r
  · exact block17 r
  · exact block18 r
  · exact block19 r
  · exact block20 r
  · exact block21 r
  · exact block22 r
  · exact block23 r
  · exact block24 r
  · exact block25 r
  · exact block26 r
  · exact block27 r
  · exact block28 r
  · exact block29 r
  · exact block30 r

/-- All semiprime endpoints of rank at least 16 through 1024. -/
theorem verified_prefix (s : ℕ) (hs : isSemiprime s)
    (hr : 16 ≤ semiprimeRank s) (h : s ≤ 1024) :
    ∃ a d : ℕ, 0 < d ∧ a+2*d = s ∧ isSemiprime a ∧ isSemiprime (a+d) := by
  have hlo : 46 ≤ s := by
    by_contra! hn
    have hm := rank_mono (show s ≤ 45 by omega)
    rw [rank_cut] at hm
    omega
  have hc := cover s hlo h ((semi_cert (by omega) (by omega)).mp hs)
  let d := jumpAt s
  change 0 < d ∧ 2*d < s ∧ (factorsAt (s-2*d)).length = 2 ∧
    (factorsAt (s-d)).length = 2 at hc
  obtain ⟨hp, hd, ha, hb⟩ := hc
  refine ⟨s-2*d, d, hp, by omega, (semi_cert (by omega) (by omega)).mpr ha, ?_⟩
  rw [show s-2*d+d=s-d by omega]
  exact (semi_cert (by omega) (by omega)).mpr hb

/-- The even semiprime tail. -/
def H1 : Prop := ∀ s : ℕ, isSemiprime s → 16 ≤ semiprimeRank s →
  1024 < s → s % 2 = 0 →
  ∃ a d : ℕ, 0 < d ∧ a+2*d = s ∧ isSemiprime a ∧ isSemiprime (a+d)

/-- The odd semiprime tail. -/
def H2 : Prop := ∀ s : ℕ, isSemiprime s → 16 ≤ semiprimeRank s →
  1024 < s → s % 2 = 1 →
  ∃ a d : ℕ, 0 < d ∧ a+2*d = s ∧ isSemiprime a ∧ isSemiprime (a+d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373887.main := by
  intro h1 h2 s hs hr
  by_cases ht : s ≤ 1024
  · exact verified_prefix s hs hr ht
  · rcases Nat.mod_two_eq_zero_or_one s with h | h
    · exact h1 s hs hr (by omega) h
    · exact h2 s hs hr (by omega) h

end OMA.R_oeis_a373887_R1
