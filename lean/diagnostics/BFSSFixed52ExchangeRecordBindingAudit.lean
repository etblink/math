import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ExchangeRecordBinding

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52

/-- A largest two-block orbit has 260 source records. -/
theorem exchange_pair_041_050 : exchangeGroupCheck [41, 50] = true := by
  decide +kernel

#print axioms exchange_pair_041_050

/-- A largest singleton orbit has 85 source records. -/
theorem exchange_single_036 : exchangeGroupCheck [36] = true := by
  decide +kernel

#print axioms exchange_single_036

/-- Dropping the exchange partner must fail the actual source check. -/
theorem exchange_missing_partner_control : exchangeGroupCheck [41] = false := by
  decide +kernel

#print axioms exchange_missing_partner_control

theorem exchange_pair_all_coordinates (m : Occupation) :
    recordSum (exchangeMask m).val (exchangeGroupRecords [41, 50]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [41, 50]) :=
  exchangeGroupCheck_sound [41, 50] exchange_pair_041_050 m

#print axioms exchange_pair_all_coordinates

theorem exchange_single_all_coordinates (m : Occupation) :
    recordSum (exchangeMask m).val (exchangeGroupRecords [36]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [36]) :=
  exchangeGroupCheck_sound [36] exchange_single_036 m

#print axioms exchange_single_all_coordinates

end FCP.BFSSFixed52Independent
