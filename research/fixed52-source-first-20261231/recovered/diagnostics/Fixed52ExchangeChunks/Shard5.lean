import diagnostics.Fixed52ExchangeChunks.T003
import diagnostics.Fixed52ExchangeChunks.T007
import diagnostics.Fixed52ExchangeChunks.T010
import diagnostics.Fixed52ExchangeChunks.T017
import diagnostics.Fixed52ExchangeChunks.T029
import diagnostics.Fixed52ExchangeChunks.T030
import diagnostics.Fixed52ExchangeChunks.T039
import diagnostics.Fixed52ExchangeChunks.T043
import diagnostics.Fixed52ExchangeChunks.T051
import diagnostics.Fixed52ExchangeChunks.T066
import diagnostics.Fixed52ExchangeChunks.T070
import diagnostics.Fixed52ExchangeChunks.T074
import diagnostics.Fixed52ExchangeChunks.T075
import diagnostics.Fixed52ExchangeChunks.T082
import diagnostics.Fixed52ExchangeChunks.T099
import diagnostics.Fixed52ExchangeChunks.T103
import diagnostics.Fixed52ExchangeChunks.T110
import diagnostics.Fixed52ExchangeChunks.T129
import diagnostics.Fixed52ExchangeChunks.T133
import diagnostics.Fixed52ExchangeChunks.T137
import diagnostics.Fixed52ExchangeChunks.T145
import diagnostics.Fixed52ExchangeChunks.T147
import diagnostics.Fixed52ExchangeChunks.T163
import diagnostics.Fixed52ExchangeChunks.T167
import diagnostics.Fixed52ExchangeChunks.T181
import diagnostics.Fixed52ExchangeChunks.T195
import diagnostics.Fixed52ExchangeChunks.T202
import diagnostics.Fixed52ExchangeChunks.T209
import diagnostics.Fixed52ExchangeChunks.T221
import diagnostics.Fixed52ExchangeChunks.T222
import diagnostics.Fixed52ExchangeChunks.T234
import diagnostics.Fixed52ExchangeChunks.T241

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard5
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

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [70, 133]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [70, 133]) := by
  intro m
  have hp : exchangeGroupRecords [70, 133] = colorSourceBlock 70 ++ colorSourceBlock 133 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T133.block_transport, FCP.BFSSFixed52ExchangeChunks.T070.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [202, 209]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [202, 209]) := by
  intro m
  have hp : exchangeGroupRecords [202, 209] = colorSourceBlock 202 ++ colorSourceBlock 209 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T209.block_transport, FCP.BFSSFixed52ExchangeChunks.T202.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [82, 137]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [82, 137]) := by
  intro m
  have hp : exchangeGroupRecords [82, 137] = colorSourceBlock 82 ++ colorSourceBlock 137 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T137.block_transport, FCP.BFSSFixed52ExchangeChunks.T082.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [74, 145]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [74, 145]) := by
  intro m
  have hp : exchangeGroupRecords [74, 145] = colorSourceBlock 74 ++ colorSourceBlock 145 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T145.block_transport, FCP.BFSSFixed52ExchangeChunks.T074.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [110, 181]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [110, 181]) := by
  intro m
  have hp : exchangeGroupRecords [110, 181] = colorSourceBlock 110 ++ colorSourceBlock 181 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T181.block_transport, FCP.BFSSFixed52ExchangeChunks.T110.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [75, 147]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [75, 147]) := by
  intro m
  have hp : exchangeGroupRecords [75, 147] = colorSourceBlock 75 ++ colorSourceBlock 147 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T147.block_transport, FCP.BFSSFixed52ExchangeChunks.T075.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [43, 51]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [43, 51]) := by
  intro m
  have hp : exchangeGroupRecords [43, 51] = colorSourceBlock 43 ++ colorSourceBlock 51 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T051.block_transport, FCP.BFSSFixed52ExchangeChunks.T043.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [103, 167]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [103, 167]) := by
  intro m
  have hp : exchangeGroupRecords [103, 167] = colorSourceBlock 103 ++ colorSourceBlock 167 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T167.block_transport, FCP.BFSSFixed52ExchangeChunks.T103.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [10, 17]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [10, 17]) := by
  intro m
  have hp : exchangeGroupRecords [10, 17] = colorSourceBlock 10 ++ colorSourceBlock 17 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T017.block_transport, FCP.BFSSFixed52ExchangeChunks.T010.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [66, 129]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [66, 129]) := by
  intro m
  have hp : exchangeGroupRecords [66, 129] = colorSourceBlock 66 ++ colorSourceBlock 129 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T129.block_transport, FCP.BFSSFixed52ExchangeChunks.T066.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [234, 241]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [234, 241]) := by
  intro m
  have hp : exchangeGroupRecords [234, 241] = colorSourceBlock 234 ++ colorSourceBlock 241 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T241.block_transport, FCP.BFSSFixed52ExchangeChunks.T234.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [221, 222]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [221, 222]) := by
  intro m
  have hp : exchangeGroupRecords [221, 222] = colorSourceBlock 221 ++ colorSourceBlock 222 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T222.block_transport, FCP.BFSSFixed52ExchangeChunks.T221.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [99, 163]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [99, 163]) := by
  intro m
  have hp : exchangeGroupRecords [99, 163] = colorSourceBlock 99 ++ colorSourceBlock 163 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T163.block_transport, FCP.BFSSFixed52ExchangeChunks.T099.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [29, 30]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [29, 30]) := by
  intro m
  have hp : exchangeGroupRecords [29, 30] = colorSourceBlock 29 ++ colorSourceBlock 30 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T030.block_transport, FCP.BFSSFixed52ExchangeChunks.T029.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [39]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [39]) := by
  intro m
  have hp : exchangeGroupRecords [39] = colorSourceBlock 39 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T039.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [7]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [7]) := by
  intro m
  have hp : exchangeGroupRecords [7] = colorSourceBlock 7 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T007.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [195]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [195]) := by
  intro m
  have hp : exchangeGroupRecords [195] = colorSourceBlock 195 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T195.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [3]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [3]) := by
  intro m
  have hp : exchangeGroupRecords [3] = colorSourceBlock 3 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T003.block_transport m

def blocks : List (Fin 256) := [70, 133, 202, 209, 82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [70, 133] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [202, 209] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [82, 137] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [74, 145] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [110, 181] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [75, 147] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [43, 51] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [103, 167] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [10, 17] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [66, 129] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [234, 241] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [221, 222] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [99, 163] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [29, 30] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [39] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [7] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [195] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [3] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [3] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [195, 3] := by
  exact invariant_append_named [195] [3] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [7, 195, 3] := by
  exact invariant_append_named [7] [195, 3] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [39, 7, 195, 3] := by
  exact invariant_append_named [39] [7, 195, 3] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [29, 30] [39, 7, 195, 3] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [99, 163] [29, 30, 39, 7, 195, 3] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [221, 222] [99, 163, 29, 30, 39, 7, 195, 3] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [234, 241] [221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [66, 129] [234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [10, 17] [66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [103, 167] [10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [43, 51] [103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [75, 147] [43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [110, 181] [75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [74, 145] [110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [82, 137] [74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [202, 209, 82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [202, 209] [82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [70, 133, 202, 209, 82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] := by
  exact invariant_append_named [70, 133] [202, 209, 82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard5
