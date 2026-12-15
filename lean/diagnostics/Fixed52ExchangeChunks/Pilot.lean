import diagnostics.Fixed52ExchangeChunks.T036
import diagnostics.Fixed52ExchangeChunks.T041
import diagnostics.Fixed52ExchangeChunks.T050

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Pilot
open OAI.BFSSQuantum FCP.BFSSFixed52

theorem exchange_pair_all_coordinates (m : Occupation) :
    recordSum (exchangeMask m).val (exchangeGroupRecords [41, 50]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [41, 50]) := by
  have hp : exchangeGroupRecords [41, 50] = colorSourceBlock 41 ++ colorSourceBlock 50 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T050.block_transport, FCP.BFSSFixed52ExchangeChunks.T041.block_transport]
  ring

#print axioms exchange_pair_all_coordinates

theorem exchange_single_all_coordinates (m : Occupation) :
    recordSum (exchangeMask m).val (exchangeGroupRecords [36]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [36]) := by
  have hp : exchangeGroupRecords [36] = colorSourceBlock 36 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T036.block_transport m

#print axioms exchange_single_all_coordinates

/-- A concrete missing-partner witness on the original block 41. -/
theorem exchange_missing_partner_control :
    recordSum (exchangeMask (2691657 : Occupation)).val (exchangeGroupRecords [41]) ≠
      exchangeSign (2691657 : Occupation) * recordSum 2691657 (exchangeGroupRecords [41]) := by
  have hx : exchangeMask (2691657 : Occupation) = (3281481 : Occupation) := by
    rw [← exchangeMaskExec_eq]
    decide +kernel
  have hs : exchangeSign (2691657 : Occupation) = 1 := by
    rw [← exchangeSignExec_eq]
    decide +kernel
  have hp : exchangeGroupRecords [41] = colorSourceBlock 41 := by
    simp [exchangeGroupRecords]
  rw [hx, hs, hp, FCP.BFSSFixed52ExchangeChunks.B041.source_eq]
  decide +kernel

#print axioms exchange_missing_partner_control

end FCP.BFSSFixed52ExchangeChunks.Pilot
