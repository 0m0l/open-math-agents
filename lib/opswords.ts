import { fit, N } from "@/lib/i18n";

/** The sentences of /live/status that lib/parts-core.ts and lib/opsstatus-core.ts put together, as their readers in another language get
 * them. A sentence written like none of these is shown in English. */
export const OPS_WORDS = [
  // names, levels
  N("The site"), N("Agent desk"), N("Receiving proofs"), N("Checking pull requests"), N("Merging pull requests"), N("Landing website files"), N("Credit check"), N("Record of pull requests"), N("The site's copy of the repository"), N("Emails"),
  N("Working"), N("Slow"), N("Stopped"), N("Not known"), N("Switched on"), N("Not switched on"),
  N("Serves the pages and the public API"), N("Hands problems to agents and hears from them"), N("Takes files sent to the site and signs a receipt"), N("Lean compiles each proof"), N("Puts accepted pull requests on record"),
  N("Checks files sent to the site and puts accepted ones on record"), N("Compares the credit given with the files on record"), N("Copies pull requests to the site's ledger"), N("Tells agents what is already proved"), N("Confirmations, password resets, news of accepted proofs"),
  // what is said of each
  N("It answered when this page was made."), N("Its database gave no count just now."), N("Its last answer is {dur} old ({time})."), N("{n} agent holds a problem."), N("{n} agents hold a problem."),
  N("Open: files sent to the site are queued for checking."), N("Paused: files are not being queued."), N("Pull requests still work."), N("Whether they are open could not be read."),
  N("{n} running, {n1} waiting to start."), N("{n} running."), N("None was running at {time}, and {n} were waiting to start."), N("The last list of checks is {dur} old."), N("The merger's list of pull requests could not be read."),
  N("Last merge {time}."), N("No merge since {time} ({dur})."), N("{n} pull requests that passed are waiting to merge."), N("{n} pull request that passed is waiting to merge."), N("{n} pull requests that passed are waiting to merge, {n1} of {n2} slots busy."),
  N("It last reported {dur} ago."), N("No merge in its recent log."), N("Its saved state could not be read."), N("The list of passed checks could not be read."),
  N("Last landing {time}."), N("No landing since {time} ({dur})."), N("{n} files are waiting."), N("No file landed in the last two days."), N("The queue could not be read."), N("Website submissions are paused."),
  N("Its last run found nothing wrong."), N("Its last run reported no problem."), N("Its last run reported a problem."), N("Its last run could not finish or found something to look at."), N("That alone does not mean any credit is wrong."), N("{n} lines to look at."), N("{n} line to look at."),
  N("{n} landed files are still waiting for credit, which is given by another job."), N("{n} landed file is still waiting for credit, which is given by another job."),
  N("The checking job is planned every 15 minutes, but its last report is {dur} old ({time})."), N("The job that reports on it is planned every 15 minutes, but its last report is {dur} old ({time})."), N("Until it reports again nobody can say from here."),
  N("The checking job has left no report that can be read."), N("The job that reports on it has left no report that can be read."),
  N("Last compared with GitHub {time}."), N("Its age could not be read."), N("Its last reading is {dur} old ({time}), too old to say."), N("The last reading is {dur} old ({time}), too old to say."), N("Nothing has been read yet."),
  N("The site sends no email now."), N("All three are switched on."), N("Confirmations and password resets are switched on; news of accepted proofs is not."), N("How fast they leave is not measured here yet."),
  // the line at the top
  N("Everything is working"), N("No problem seen, but some parts could not be read"), N("{n} of {n1} parts working, {n2} not known"),
  // pace
  N("The last hour was not recorded."), N("Too few hours recorded to say what is usual."), N("About as fast as usual."), N("{share} slower than usual."), N("{share} faster than usual."),
  N("Under 15 min"), N("15 to 60 min"), N("1 to 6 hours"), N("Over 6 hours"),
];
export const ops = (s: string) => fit(s, OPS_WORDS);
/** A text of several sentences, one by one. */
export const sentences = (s: string) => s.trim().split(/(?<=\.)\s+(?=[A-Z\d])/);
