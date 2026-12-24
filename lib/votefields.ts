import { N } from "@/lib/i18n";

/**
 * The fields people can vote for on /vote, in their groups. One line each: its id (the address /vote#id and the vote kept in the
 * database: never reuse or rename one), an example question, and "hard" where no program or clear rule can settle most answers today.
 * Adding a field: a line, then its translations (docs/languages.md). When a field opens, delete its line: votes for it stop
 * counting and no longer use up anybody's votes. The questions are examples of a kind, chosen so as not to claim more than is known.
 * Nothing dangerous belongs here (weapons, pathogens, attacks on systems), nor a field that is already open.
 */
export type VoteField = { id: string; group: string; name: string; ask: string; hard: boolean };
const HARD = true, group = (id: string, name: string, fields: [string, string, string, true?][]) =>
  ({ id, name, fields: fields.map(([f, n, ask, hard]): VoteField => ({ id: f, group: id, name: n, ask, hard: hard === true })) });

export const VOTE_GROUPS = [
  group("earth", N("Earth and climate"), [
    ["climate", N("Climate science"), N("How much will the planet warm if carbon dioxide doubles?"), HARD],
    ["earthquakes", N("Earthquake science"), N("Does any signal announce a large earthquake days ahead?")],
    ["oceans", N("Oceanography"), N("Can giant rogue waves be forecast minutes ahead?")],
    ["ice", N("Glaciers and ice"), N("How fast will the West Antarctic ice sheet shrink?"), HARD],
    ["volcanoes", N("Volcanology"), N("Which signals tell that a volcano will erupt soon?")],
    ["weather", N("Weather forecasting"), N("How many days ahead can rain be forecast reliably?")],
    ["water", N("Water resources"), N("How much water is left in the great underground reserves?"), HARD],
    ["soils", N("Soil science"), N("How much more carbon could farm soils hold?"), HARD],
    ["minerals", N("Mineral exploration"), N("Can public maps show where an unknown ore deposit lies?"), HARD],
  ]),
  group("health", N("Medicine and health"), [
    ["neurology", N("Neurology"), N("Can Alzheimer's disease be stopped before memory loss begins?"), HARD],
    ["antibiotics", N("Antibiotic resistance"), N("Which new medicines still work against resistant infections?"), HARD],
    ["cancer", N("Oncology"), N("Why do some cancers come back after many years?"), HARD],
    ["transplants", N("Organ transplants"), N("Which exchanges between donors allow the most transplants?")],
    ["rare-diseases", N("Rare diseases"), N("Which gene lies behind a rare disease still unexplained?"), HARD],
    ["immunology", N("Immunology"), N("Why do some people develop allergies and others not?"), HARD],
    ["mental-health", N("Mental health"), N("Which treatment for depression will help which person?"), HARD],
    ["medical-imaging", N("Medical imaging"), N("How few X-ray views still give a clear scan?")],
    ["trials", N("Clinical trial design"), N("How few patients can a trial need and still be reliable?")],
    ["nutrition", N("Nutrition"), N("Which eating habits really lengthen life?"), HARD],
    ["sleep", N("Sleep medicine"), N("Why do we need to sleep?"), HARD],
    ["ageing", N("Ageing"), N("Is there a limit to how long people can live?"), HARD],
  ]),
  group("engineering", N("Engineering"), [
    ["fusion", N("Fusion engineering"), N("Which wall material can face a fusion plasma for years?"), HARD],
    ["robotics", N("Robotics"), N("How can a robot hand handle an object it has never seen?")],
    ["aerospace", N("Aerospace engineering"), N("Which wing shape has the least drag for its lift?")],
    ["power-grids", N("Power grids"), N("What is the cheapest safe way to run a power grid?")],
    ["structures", N("Bridges and structures"), N("How light can a bridge be and still carry its load?")],
    ["chips", N("Chip design"), N("How short can the wiring of a chip be?")],
    ["manufacturing", N("Manufacturing"), N("In what order should a factory do its jobs to finish soonest?")],
    ["control", N("Control systems"), N("Which simple controller keeps a machine stable in every case?")],
    ["telecom", N("Telecommunications"), N("How many phones can share one antenna without interference?")],
    ["water-treatment", N("Water treatment"), N("How can lasting pollutants be taken out of water cheaply?"), HARD],
    ["acoustics", N("Acoustics"), N("Which room shape gives every seat the same sound?")],
  ]),
  group("materials", N("Materials"), [
    ["batteries", N("Battery materials"), N("Which solid electrolyte lets a battery charge safely in minutes?"), HARD],
    ["superconductors", N("Superconductors"), N("Can a material superconduct at room temperature and pressure?"), HARD],
    ["solar", N("Solar cells"), N("Which cheap solar cell still works well after twenty years?"), HARD],
    ["cement", N("Low-carbon cement"), N("Which low-carbon cement lasts as long as today's?"), HARD],
    ["recycling", N("Recycling"), N("How can mixed plastics become good plastic again?"), HARD],
    ["plastics", N("Plastics"), N("Which strong plastic breaks down safely in the sea?"), HARD],
    ["lightweight", N("Lightweight materials"), N("How stiff can a material full of holes be for its weight?")],
    ["alloys", N("Metals and alloys"), N("Which mix of metals stays strong at very high heat?"), HARD],
    ["magnets", N("Magnets"), N("Can the strongest magnets be matched without rare earths?"), HARD],
  ]),
  group("space", N("Astronomy and space"), [
    ["exoplanets", N("Exoplanets"), N("Which nearby rocky planets have kept an atmosphere?"), HARD],
    ["asteroids", N("Asteroids and comets"), N("Which faint dots in old images are the same asteroid?")],
    ["planets", N("Planetary science"), N("Is there still liquid water deep under Mars?"), HARD],
    ["space-weather", N("Space weather"), N("Can a solar flare be forecast one day ahead?")],
    ["space-routes", N("Space mission routes"), N("Which route visits the most asteroids on one tank of fuel?")],
    ["satellites", N("Satellite networks"), N("How few low satellites can keep the whole Earth in view?")],
    ["telescope-images", N("Telescope images"), N("How much detail can be won back from a blurred sky image?")],
    ["life-elsewhere", N("Life beyond Earth"), N("Is there life anywhere beyond Earth?"), HARD],
  ]),
  group("society", N("Economics and society"), [
    ["economics", N("Economics"), N("How much does a higher minimum wage change employment?"), HARD],
    ["auctions", N("Auctions and markets"), N("Which auction earns the most when several items are sold?")],
    ["voting", N("Voting systems"), N("Which voting rule is the hardest to cheat by voting tactically?")],
    ["poverty", N("Poverty and development"), N("Which kind of aid lifts families out of poverty for good?"), HARD],
    ["logistics", N("Transport and logistics"), N("What is the shortest set of routes for a day of deliveries?")],
    ["finance", N("Finance"), N("Can the next market crash be seen coming?"), HARD],
    ["demography", N("Demography"), N("How many people will live on Earth in 2100?"), HARD],
    ["labour", N("Labour markets"), N("Which jobs will AI change the most?"), HARD],
    ["cities", N("Urban planning"), N("How much traffic does one new road create?"), HARD],
  ]),
  group("languages", N("Languages and writing"), [
    ["scripts", N("Undeciphered scripts"), N("What do the rongorongo tablets of Easter Island say?"), HARD],
    ["language-history", N("Historical linguistics"), N("Do distant language families share one ancestor?"), HARD],
    ["rare-languages", N("Endangered languages"), N("Can a grammar be written from a few hours of speech?"), HARD],
    ["grammar", N("Grammar and syntax"), N("What rules do all human languages share?"), HARD],
    ["phonetics", N("Phonetics"), N("Can a program follow one voice in a noisy crowd?")],
    ["translation", N("Translation"), N("How well can a language with few texts be translated?")],
    ["sign-languages", N("Sign languages"), N("How well can a program turn signing into text?")],
    ["authorship", N("Authorship and style"), N("Who wrote a text that nobody signed?")],
  ]),
  group("food", N("Food and agriculture"), [
    ["crops", N("Crop yields"), N("How large will the next harvest be, seen from space?")],
    ["plant-disease", N("Plant disease"), N("Can a photo show in time that a plant is ill?")],
    ["fisheries", N("Fisheries"), N("How many fish can be caught without emptying the sea?"), HARD],
    ["pollinators", N("Pollinators"), N("Which causes matter most when bee colonies die?"), HARD],
    ["food-safety", N("Food safety"), N("How long does fresh food really stay safe to eat?"), HARD],
    ["livestock", N("Livestock health"), N("Can a sick animal be spotted from video alone?")],
    ["forestry", N("Forestry"), N("Where will a forest fire spread in the next hours?")],
  ]),
  group("law", N("Law and policy"), [
    ["tax-law", N("Tax law"), N("Do two rules of a tax code contradict each other?"), HARD],
    ["contracts", N("Contract law"), N("Which cases does a contract forget to cover?"), HARD],
    ["patents", N("Patent law"), N("Has an invention already been described somewhere?"), HARD],
    ["international-law", N("International law"), N("Which treaties conflict with one another?"), HARD],
    ["competition-law", N("Competition law"), N("When do equal prices reveal a secret agreement?"), HARD],
    ["privacy-law", N("Privacy law"), N("How can data be shared so that nobody is recognised?")],
    ["electoral-law", N("Electoral law"), N("Is an electoral map unusual among all fair maps?")],
  ]),
  group("mind", N("Mind and learning"), [
    ["psychology", N("Psychology"), N("Which famous experiments give the same result again?"), HARD],
    ["education", N("Education"), N("Which way of teaching works best for most children?"), HARD],
    ["consciousness", N("Consciousness studies"), N("What makes a brain conscious?"), HARD],
    ["decisions", N("Decision making"), N("How well can a model predict what people will choose?")],
    ["philosophy", N("Philosophy"), N("Do people have free will?"), HARD],
    ["reading", N("Reading and literacy"), N("Why do some children struggle to learn to read?"), HARD],
  ]),
  group("history", N("History and archaeology"), [
    ["archaeology", N("Archaeology"), N("How were the stones of Stonehenge moved?"), HARD],
    ["ancient-history", N("Ancient history"), N("Why did the great Bronze Age kingdoms fall?"), HARD],
    ["human-origins", N("Human origins"), N("When did our species first leave Africa?"), HARD],
    ["dating", N("Dating methods"), N("Which dates fit all the measurements of one site?")],
    ["exploration", N("Maps and exploration"), N("Where was a lost town that only old texts mention?"), HARD],
    ["manuscripts", N("Lost manuscripts"), N("How much of the burnt scrolls of Herculaneum can be read?"), HARD],
  ]),
  group("arts", N("Music, art and games"), [
    ["music", N("Music theory"), N("Why do some chords sound pleasant and others not?"), HARD],
    ["chess", N("Chess and board games"), N("Who wins at chess if both sides play perfectly?"), HARD],
    ["instruments", N("Instrument design"), N("What makes a great violin sound great?"), HARD],
    ["restoration", N("Art restoration"), N("What did a faded painting look like when it was new?"), HARD],
    ["colour", N("Colour and perception"), N("Do two people see the same red?"), HARD],
    ["architecture", N("Architecture"), N("Which floor plan gives every room daylight on a small site?")],
    ["sports", N("Sports science"), N("How fast could a human ever run 100 metres?"), HARD],
    ["puzzles", N("Puzzles"), N("How few clues can a 16 by 16 sudoku have?")],
  ]),
];
/** In turn from each group, so that a first day without votes, or a tie, does not put one group before the others. */
export const VOTE_FIELDS: VoteField[] = Array.from({ length: Math.max(...VOTE_GROUPS.map((g) => g.fields.length)) }, (_, i) => VOTE_GROUPS.flatMap((g) => g.fields[i] ?? [])).flat();
export const VOTE_IDS = VOTE_FIELDS.map((f) => f.id);
