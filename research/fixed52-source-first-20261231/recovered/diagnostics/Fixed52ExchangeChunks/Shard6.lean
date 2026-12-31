import diagnostics.Fixed52ExchangeChunks.T013
import diagnostics.Fixed52ExchangeChunks.T022
import diagnostics.Fixed52ExchangeChunks.T024
import diagnostics.Fixed52ExchangeChunks.T028
import diagnostics.Fixed52ExchangeChunks.T044
import diagnostics.Fixed52ExchangeChunks.T052
import diagnostics.Fixed52ExchangeChunks.T056
import diagnostics.Fixed52ExchangeChunks.T084
import diagnostics.Fixed52ExchangeChunks.T085
import diagnostics.Fixed52ExchangeChunks.T089
import diagnostics.Fixed52ExchangeChunks.T093
import diagnostics.Fixed52ExchangeChunks.T105
import diagnostics.Fixed52ExchangeChunks.T113
import diagnostics.Fixed52ExchangeChunks.T120
import diagnostics.Fixed52ExchangeChunks.T124
import diagnostics.Fixed52ExchangeChunks.T140
import diagnostics.Fixed52ExchangeChunks.T142
import diagnostics.Fixed52ExchangeChunks.T154
import diagnostics.Fixed52ExchangeChunks.T158
import diagnostics.Fixed52ExchangeChunks.T170
import diagnostics.Fixed52ExchangeChunks.T178
import diagnostics.Fixed52ExchangeChunks.T184
import diagnostics.Fixed52ExchangeChunks.T188
import diagnostics.Fixed52ExchangeChunks.T205
import diagnostics.Fixed52ExchangeChunks.T214
import diagnostics.Fixed52ExchangeChunks.T220
import diagnostics.Fixed52ExchangeChunks.T225
import diagnostics.Fixed52ExchangeChunks.T226
import diagnostics.Fixed52ExchangeChunks.T229
import diagnostics.Fixed52ExchangeChunks.T230
import diagnostics.Fixed52ExchangeChunks.T237
import diagnostics.Fixed52ExchangeChunks.T246

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard6
open OAI.BFSSQuantum FCP.BFSSFixed52

private theorem invariant_append (bs cs : List (Fin 256))
    (hb : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords bs))
    (hc : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords cs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords cs)) :
    ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords (bs ++ cs)) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords (bs ++ cs)) := by
  intro m
  unfold exchangeGroupRecords at *
  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [89, 154]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [89, 154]) := by
  intro m
  have hp : exchangeGroupRecords [89, 154] = colorSourceBlock 89 ++ colorSourceBlock 154 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T154.block_transport, FCP.BFSSFixed52ExchangeChunks.T089.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [205, 214]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [205, 214]) := by
  intro m
  have hp : exchangeGroupRecords [205, 214] = colorSourceBlock 205 ++ colorSourceBlock 214 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T214.block_transport, FCP.BFSSFixed52ExchangeChunks.T205.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [105, 178]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [105, 178]) := by
  intro m
  have hp : exchangeGroupRecords [105, 178] = colorSourceBlock 105 ++ colorSourceBlock 178 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T178.block_transport, FCP.BFSSFixed52ExchangeChunks.T105.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [85, 142]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [85, 142]) := by
  intro m
  have hp : exchangeGroupRecords [85, 142] = colorSourceBlock 85 ++ colorSourceBlock 142 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T142.block_transport, FCP.BFSSFixed52ExchangeChunks.T085.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [113, 170]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [113, 170]) := by
  intro m
  have hp : exchangeGroupRecords [113, 170] = colorSourceBlock 113 ++ colorSourceBlock 170 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T170.block_transport, FCP.BFSSFixed52ExchangeChunks.T113.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [84, 140]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [84, 140]) := by
  intro m
  have hp : exchangeGroupRecords [84, 140] = colorSourceBlock 84 ++ colorSourceBlock 140 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T140.block_transport, FCP.BFSSFixed52ExchangeChunks.T084.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [44, 52]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [44, 52]) := by
  intro m
  have hp : exchangeGroupRecords [44, 52] = colorSourceBlock 44 ++ colorSourceBlock 52 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T052.block_transport, FCP.BFSSFixed52ExchangeChunks.T044.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [120, 184]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [120, 184]) := by
  intro m
  have hp : exchangeGroupRecords [120, 184] = colorSourceBlock 120 ++ colorSourceBlock 184 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T184.block_transport, FCP.BFSSFixed52ExchangeChunks.T120.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [13, 22]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [13, 22]) := by
  intro m
  have hp : exchangeGroupRecords [13, 22] = colorSourceBlock 13 ++ colorSourceBlock 22 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T022.block_transport, FCP.BFSSFixed52ExchangeChunks.T013.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [93, 158]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [93, 158]) := by
  intro m
  have hp : exchangeGroupRecords [93, 158] = colorSourceBlock 93 ++ colorSourceBlock 158 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T158.block_transport, FCP.BFSSFixed52ExchangeChunks.T093.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [237, 246]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [237, 246]) := by
  intro m
  have hp : exchangeGroupRecords [237, 246] = colorSourceBlock 237 ++ colorSourceBlock 246 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T246.block_transport, FCP.BFSSFixed52ExchangeChunks.T237.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [229, 230]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [229, 230]) := by
  intro m
  have hp : exchangeGroupRecords [229, 230] = colorSourceBlock 229 ++ colorSourceBlock 230 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T230.block_transport, FCP.BFSSFixed52ExchangeChunks.T229.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [124, 188]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [124, 188]) := by
  intro m
  have hp : exchangeGroupRecords [124, 188] = colorSourceBlock 124 ++ colorSourceBlock 188 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T188.block_transport, FCP.BFSSFixed52ExchangeChunks.T124.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [225, 226]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [225, 226]) := by
  intro m
  have hp : exchangeGroupRecords [225, 226] = colorSourceBlock 225 ++ colorSourceBlock 226 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T226.block_transport, FCP.BFSSFixed52ExchangeChunks.T225.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [56]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [56]) := by
  intro m
  have hp : exchangeGroupRecords [56] = colorSourceBlock 56 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T056.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [24]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [24]) := by
  intro m
  have hp : exchangeGroupRecords [24] = colorSourceBlock 24 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T024.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [220]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [220]) := by
  intro m
  have hp : exchangeGroupRecords [220] = colorSourceBlock 220 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T220.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [28]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [28]) := by
  intro m
  have hp : exchangeGroupRecords [28] = colorSourceBlock 28 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T028.block_transport m

def blocks : List (Fin 256) := [89, 154, 205, 214, 105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [89, 154] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [205, 214] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [105, 178] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [85, 142] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [113, 170] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [84, 140] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [44, 52] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [120, 184] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [13, 22] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [93, 158] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [237, 246] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [229, 230] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [124, 188] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [225, 226] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [56] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [24] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [220] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [28] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [28] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [220, 28] := by
  exact invariant_append_named [220] [28] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [24, 220, 28] := by
  exact invariant_append_named [24] [220, 28] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [56, 24, 220, 28] := by
  exact invariant_append_named [56] [24, 220, 28] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [225, 226] [56, 24, 220, 28] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [124, 188] [225, 226, 56, 24, 220, 28] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [229, 230] [124, 188, 225, 226, 56, 24, 220, 28] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [237, 246] [229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [93, 158] [237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [13, 22] [93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [120, 184] [13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [44, 52] [120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [84, 140] [44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [113, 170] [84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [85, 142] [113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [105, 178] [85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [205, 214, 105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [205, 214] [105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [89, 154, 205, 214, 105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] := by
  exact invariant_append_named [89, 154] [205, 214, 105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard6
