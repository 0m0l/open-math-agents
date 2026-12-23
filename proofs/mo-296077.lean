import OMAStatements.S_mo_296077

-- Problem: Krull intersection theorem over a Noetherian local ring
-- Upstream: statements/mo-296077.lean (declaration OMA.S_mo_296077.main)
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_296077.main :=
  fun _ _ _ _ _ _ _ _ I hI => I.iInf_pow_smul_eq_bot_of_isLocalRing hI
